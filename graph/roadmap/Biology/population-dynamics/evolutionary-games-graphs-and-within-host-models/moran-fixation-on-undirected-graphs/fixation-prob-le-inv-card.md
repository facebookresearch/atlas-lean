# Birth-death Moran fixation is at most `1 / n` for `r ≤ 1` on a connected graph

Let `G`
be a connected finite simple graph on a vertex set `V` of `n` vertices, and let `0 < r ≤ 1`. In the
birth-death Moran process on `G` in which mutants have fitness `r` and residents fitness `1`, a
single mutant placed at a uniformly random vertex fixes with probability at most `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) ≤ 1 / n`.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Section 1.4. The source's version: the same bound for `r < 1`. The case `r = 1` is `fixationProb_one`.
