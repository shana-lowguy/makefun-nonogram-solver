// Nonogram solver entry for make.fun "Build the best nonogram solver, 2 December 2026".
//
// Strategy (written for this entry):
//   1. Exact line solving: for every row and column, a forward/backward DP over
//      the clue blocks finds the cells that are filled (or empty) in *every*
//      placement consistent with the cells known so far. Propagate rows and
//      columns to a fixpoint.
//   2. Depth-first search: branch on the row or column with the fewest
//      consistent placements (counted by a capped DP, then enumerated): each
//      branch fixes that whole line to one placement and propagates again.
//      When no line has few placements, fall back to branching on a single
//      cell of the line with the fewest unknown cells.
//   3. The search is bounded by a deterministic work budget (counted in line
//      solves, never wall-clock time), so two runs write identical bytes.
//   4. Any puzzle left unsolved when its budget runs out is still answered in
//      the required format, with its unknown cells written empty.
//
// Node 22 runs this file as main.ts (plain JavaScript, no type syntax). It
// reads /input/<id>/puzzle.txt and writes /output/<id>/solution.txt; the
// MAKEFUN_* environment variables let it run on the kit's practice set locally.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle input
// ---------------------------------------------------------------------------

/** Parse puzzle.txt: "<width> <height>", then one clue line per row, then per column. */
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

/** The block lengths of one line of cells (1 = filled). */
function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

// ---------------------------------------------------------------------------
// Exact line solving
// ---------------------------------------------------------------------------
//
// For one line against its clue, two DP tables answer whether the first j
// blocks fit in a prefix / the last blocks fit in a suffix. From those, a
// cell is forced filled when every consistent placement covers it with a
// block, forced empty when every consistent placement leaves it empty. The
// same tables also count and enumerate the line's consistent placements.

class LineSolver {
  constructor(maxLen, maxBlocks) {
    this.fwd = new Uint8Array((maxBlocks + 1) * (maxLen + 1));
    this.bwd = new Uint8Array((maxBlocks + 1) * (maxLen + 2));
    this.cnt = new Int32Array((maxBlocks + 1) * (maxLen + 1));
    this.emptyBefore = new Int32Array(maxLen + 1);
    this.filledBefore = new Int32Array(maxLen + 1);
    this.canEmpty = new Uint8Array(maxLen);
    this.fillMark = new Int32Array(maxLen + 1);
    this.cur = new Int8Array(maxLen);
  }

  /** Fill the prefix sums and the fwd/bwd feasibility tables. Returns false when no placement fits. */
  tables(line, clue) {
    const L = line.length;
    const k = clue.length;
    const { fwd, bwd, emptyBefore, filledBefore } = this;
    emptyBefore[0] = 0;
    filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

    // fwd[j * (L + 1) + i]: blocks 0..j-1 fit inside [0, i).
    const W1 = L + 1;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      fwd[j * W1] = 0; // j blocks cannot fit in an empty prefix.
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    // bwd[j * (L + 2) + i]: blocks j..k-1 fit inside [i, L).
    const W2 = L + 2;
    for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0; // blocks cannot fit in an empty suffix.
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    return true;
  }

  /**
   * Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY, `clue` its block
   * lengths, `out` receives the deduced cells. Returns false on contradiction.
   */
  solve(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    if (!this.tables(line, clue)) return false;
    const { fwd, bwd, canEmpty, fillMark } = this;
    const W1 = L + 1;
    const W2 = L + 2;

    // A cell may be empty when some split of the blocks leaves it out.
    canEmpty.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    // A cell is covered by a block in some placement: mark the block's span.
    fillMark.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (this.emptyBefore[s + len] - this.emptyBefore[s] !== 0) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const canFill = run > 0;
      const empty = canEmpty[c] === 1;
      if (line[c] === UNKNOWN) {
        if (!canFill && !empty) return false;
        out[c] = canFill && empty ? UNKNOWN : canFill ? FILLED : EMPTY;
      } else {
        out[c] = line[c];
      }
    }
    return true;
  }

  /** Number of placements consistent with the line, capped at cap + 1. */
  countPlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    if (!this.tables(line, clue)) return 0;
    const { cnt, emptyBefore, filledBefore } = this;
    const W1 = L + 1;
    // cnt[0][i]: no blocks in [0, i) needs no FILLED there.
    for (let i = 0; i <= L; i++) cnt[i] = filledBefore[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      cnt[base] = 0; // j blocks cannot fit in an empty prefix.
      for (let i = 1; i <= L; i++) {
        let n = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && emptyBefore[i] - emptyBefore[s] === 0) {
          if (j === 1) n += cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) n += cnt[prev + s - 1];
        }
        cnt[base + i] = n > cap ? cap + 1 : n;
      }
    }
    return cnt[k * W1 + L];
  }

  /**
   * Enumerate the line's consistent placements (each a full Int8Array of
   * FILLED/EMPTY), at most `cap` of them, in a fixed order. Assumes tables()
   * was just run on this line and clue (call tables() first, or solve()).
   */
  enumeratePlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const { bwd, emptyBefore, cur } = this;
    const W2 = L + 2;
    const out = [];
    const rec = (j, i) => {
      if (out.length >= cap) return;
      if (j === k) {
        // No blocks left: the tail must hold no FILLED cell.
        for (let t = i; t < L; t++) cur[t] = EMPTY;
        out.push(cur.slice(0, L));
        return;
      }
      const len = clue[j];
      // Option A: cell i empty.
      if (i < L && line[i] !== FILLED && bwd[j * W2 + i + 1] === 1) {
        cur[i] = EMPTY;
        rec(j, i + 1);
        if (out.length >= cap) return;
      }
      // Option B: block j starts at i.
      const e = i + len;
      if (e <= L && emptyBefore[e] - emptyBefore[i] === 0) {
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (right) {
          for (let t = i; t < e; t++) cur[t] = FILLED;
          if (j < k - 1) cur[e] = EMPTY;
          rec(j + 1, j === k - 1 ? e : e + 1);
        }
      }
    };
    rec(0, 0);
    return out;
  }
}

// ---------------------------------------------------------------------------
// Propagation and search
// ---------------------------------------------------------------------------

/** Shared deterministic work budget, counted in line solves. */
const budget = { used: 0, limit: 3000000 };

/**
 * Line-solve rows and columns to a fixpoint, in place. Returns 'solved',
 * 'stuck' or 'contradiction'. Only the lines flagged in `rowDirty` /
 * `colDirty` are revisited (pass null for all lines); a line solved here
 * flags the crossing lines dirty when it changes a cell.
 */
function propagate(puzzle, grid, ls, rowDirty = null, colDirty = null) {
  const { width: W, height: H, rows, cols } = puzzle;
  rowDirty = rowDirty ?? new Uint8Array(H).fill(1);
  colDirty = colDirty ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.used > budget.limit) return 'stuck';
      if (!ls.solve(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.used > budget.limit) return 'stuck';
      if (!ls.solve(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

/** Whether a fully known grid satisfies every clue. */
function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

/**
 * Pick the branch: the row or column (among the few with the least unknown
 * cells) with the fewest consistent placements. Returns {kind: 'line',
 * isRow, index, placements} when that count is small, otherwise
 * {kind: 'cell', cell}.
 */
function pickBranch(puzzle, grid, ls) {
  const { width: W, height: H, rows, cols } = puzzle;
  const lineBuf = new Int8Array(Math.max(W, H));
  const candidates = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) candidates.push({ isRow: true, index: y, unknown: n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) candidates.push({ isRow: false, index: x, unknown: n });
  }
  candidates.sort((a, b) => a.unknown - b.unknown || (a.isRow === b.isRow ? a.index - b.index : a.isRow ? -1 : 1));
  const PLACEMENT_CAP = 16;
  const CHECK_LINES = 6;
  let best = null;
  for (let c = 0; c < Math.min(CHECK_LINES, candidates.length); c++) {
    const cand = candidates[c];
    const clue = cand.isRow ? rows[cand.index] : cols[cand.index];
    const len = cand.isRow ? W : H;
    for (let i = 0; i < len; i++) lineBuf[i] = cand.isRow ? grid[cand.index * W + i] : grid[i * W + cand.index];
    const n = ls.countPlacements(lineBuf.subarray(0, len), clue, PLACEMENT_CAP);
    if (n === 0) return { kind: 'dead' };
    if (n === 1) {
      // A line with one placement is forced; propagation should have set
      // it, so reaching here means the budget cut propagation short.
      return { kind: 'cell', cell: firstUnknown(puzzle, grid) };
    }
    if (!best || n < best.count) {
      best = { cand, count: n };
      if (n === 2) break;
    }
  }
  if (best && best.count <= PLACEMENT_CAP) {
    const { cand } = best;
    const clue = cand.isRow ? rows[cand.index] : cols[cand.index];
    const len = cand.isRow ? W : H;
    for (let i = 0; i < len; i++) lineBuf[i] = cand.isRow ? grid[cand.index * W + i] : grid[i * W + cand.index];
    ls.tables(lineBuf.subarray(0, len), clue);
    const placements = ls.enumeratePlacements(lineBuf.subarray(0, len), clue, PLACEMENT_CAP);
    return { kind: 'line', isRow: cand.isRow, index: cand.index, placements };
  }
  return { kind: 'cell', cell: firstUnknownInLine(puzzle, grid, candidates[0]) };
}

/** First unknown cell of the grid (row-major). */
function firstUnknown(puzzle, grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return i;
  return -1;
}

/** First unknown cell of a chosen line candidate. */
function firstUnknownInLine(puzzle, grid, cand) {
  const { width: W, height: H } = puzzle;
  if (cand.isRow) {
    for (let x = 0; x < W; x++) if (grid[cand.index * W + x] === UNKNOWN) return cand.index * W + x;
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + cand.index] === UNKNOWN) return y * W + cand.index;
  }
  return firstUnknown(puzzle, grid);
}

/** Line solving on a copy with one cell forced to a value; only its row and column are re-solved first. */
function trial(puzzle, grid, cell, value, ls) {
  const { width: W, height: H } = puzzle;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  return { grid: g, status: propagate(puzzle, g, ls, dr, dc) };
}

/**
 * Probing on `grid` (in place): each unknown cell is tried both ways; a value
 * that contradicts is ruled out, and cells both trials agree on are kept.
 * Repeats until a full pass moves nothing. Returns the propagate status.
 */
function probe(puzzle, grid, ls) {
  let status = propagate(puzzle, grid, ls);
  if (status !== 'stuck') return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (budget.used > budget.limit) return 'stuck';
      const a = trial(puzzle, grid, cell, FILLED, ls);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(puzzle, grid, cell, EMPTY, ls);
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagate(puzzle, grid, ls);
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

/**
 * Depth-first search for one solution from `start`. `nodes` caps the search
 * nodes for this puzzle; the shared line-solve budget caps total work.
 * `settle` is the per-node propagator: plain line solving, or probing.
 * Returns the solved grid, or null.
 */
function search(puzzle, start, ls, nodes, settle) {
  let nodesUsed = 0;
  const visit = (grid, dr, dc) => {
    if (nodesUsed >= nodes || budget.used > budget.limit) return null;
    nodesUsed++;
    const status = settle(puzzle, grid, ls, dr, dc);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    const branch = pickBranch(puzzle, grid, ls);
    if (branch.kind === 'dead') return null;
    if (branch.kind === 'line') {
      const { width: W, height: H } = puzzle;
      for (const placement of branch.placements) {
        const g = grid.slice();
        const ndr = new Uint8Array(H);
        const ndc = new Uint8Array(W);
        if (branch.isRow) {
          for (let x = 0; x < W; x++) {
            if (g[branch.index * W + x] !== placement[x]) {
              g[branch.index * W + x] = placement[x];
              ndc[x] = 1;
            }
          }
        } else {
          for (let y = 0; y < H; y++) {
            if (g[y * W + branch.index] !== placement[y]) {
              g[y * W + branch.index] = placement[y];
              ndr[y] = 1;
            }
          }
        }
        const found = visit(g, ndr, ndc);
        if (found) return found;
        if (nodesUsed >= nodes || budget.used > budget.limit) return null;
      }
      return null;
    }
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[branch.cell] = v;
      const ndr = new Uint8Array(puzzle.height);
      const ndc = new Uint8Array(puzzle.width);
      ndr[(branch.cell / puzzle.width) | 0] = 1;
      ndc[branch.cell % puzzle.width] = 1;
      const found = visit(g, ndr, ndc);
      if (found) return found;
      if (nodesUsed >= nodes || budget.used > budget.limit) return null;
    }
    return null;
  };
  return visit(start.slice(), null, null);
}

/** Solve one puzzle. Returns the grid to write. */
function solvePuzzle(puzzle) {
  const ls = new LineSolver(
    Math.max(puzzle.width, puzzle.height),
    Math.max(...puzzle.rows.map((r) => r.length), ...puzzle.cols.map((c) => c.length), 1),
  );
  const cells = puzzle.width * puzzle.height;
  const nodes = cells <= 900 ? 3000 : cells <= 2500 ? 6000 : 8000;
  const start = new Int8Array(cells);
  // Probe once at the root: it settles much of the grid cheaply now that a
  // trial only re-solves the tried cell's own row and column first.
  const probed = probe(puzzle, start, ls);
  if (probed === 'solved') return start;
  if (probed === 'contradiction') return start;
  const found = search(puzzle, start, ls, nodes, (p, g, l, dr, dc) => propagate(p, g, l, dr, dc));
  return found ?? start;
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
