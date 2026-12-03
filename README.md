# Nonogram solver — make.fun "Build the best nonogram solver, 2 December 2026"

A single-file Node.js nonogram solver (`main.ts`, plain JavaScript) written for
this bounty. It reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` for all 10 instances of a set, within one 60-second
run.

## How it works

1. **Exact line solving.** For every row and column, a forward/backward dynamic
   program over the clue blocks finds the cells that are filled (or empty) in
   *every* placement consistent with the cells known so far. Rows and columns
   are propagated to a fixpoint, revisiting only the lines a change touches.
2. **Probing at the root.** Each unknown cell is tried both ways with line
   solving; a value that contradicts is ruled out, and cells both trials agree
   on are kept. A trial only re-solves the tried cell's own row and column
   first, so probing stays cheap.
3. **Depth-first search.** The solver branches on the row or column with the
   fewest consistent placements (counted by a capped DP, then enumerated) and
   tries each placement with propagation; when no line has few placements it
   falls back to branching on a single cell of the line with the fewest unknown
   cells.
4. **Deterministic budget.** The search is bounded by a work budget counted in
   line solves — never wall-clock time — so two runs write identical bytes.

## Local test

On the kit's practice set:

```
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice result: 6 of 10 instances solved (score 600,000), against the house
baseline's 2 of 10 (200,000). The four 60–70-a-side instances need a search
tree far beyond a 60-second wall budget for this approach; the small and
mid-size instances solve in milliseconds each.

## License

MIT (see `LICENSE`).
