# Nonogram Solver

An exact nonogram (paint-by-numbers) solver written in plain JavaScript,
built for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty. It runs as `node main.ts` on Node 22 and answers a whole set of 10
puzzles in one run, within the 60-second wall budget.

## How it works

- **Exact line solving.** Each row and column is solved with forward/backward
  dynamic programs over block placements: a cell is possibly filled iff some
  block covering it is consistent with the placements on both sides (plus its
  separators), and possibly empty iff some split of the blocks before/after it
  is consistent. A cell forced in every placement is deduced; no placement at
  all means contradiction. Scratch buffers are reused — nothing is allocated
  per line solve.
- **Propagation.** Solved lines run to a fixed point over a queue; setting a
  cell re-queues only its crossing line. Inside the search only the branched
  cell's row and column are re-seeded.
- **Probing.** At search depths 0 and 1, every unknown cell is tried both ways
  on a scratch copy; a value that contradicts forces the other.
- **Search.** Depth-first search branches on the line with the fewest
  consistent placements (counting DP, capped at 4096), then the unknown cell
  whose fill probability is closest to 1/2, likelier value first.
- **Work budget, never the clock.** One work unit per line solve /
  placement-count call, so two runs write byte-identical answers. Each puzzle
  gets its cell count × 600 units (60–70 puzzles a flat 30,000 — they resist
  exact search, so the solver fails fast there), with a 600,000 global
  backstop. Puzzles are solved smallest first, and an unsolved puzzle still
  gets a valid-format grid (unknowns as `.`).

## Practice-set result

Grade-local on the kit's practice set: **600,000 / 1,000,000** — the six
puzzles up to 50 a side solved, the four 60–70 puzzles left unsolved by
design. Both executions took ~5.3 s of the 60 s budget and reproduced byte
for byte.

## License

MIT — see `LICENSE`.
