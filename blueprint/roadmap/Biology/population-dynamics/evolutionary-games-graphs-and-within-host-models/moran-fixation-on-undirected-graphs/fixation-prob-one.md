# Neutral fixation probability of the birth-death Moran process on a connected graph

Let
`G` be a connected finite simple graph on a vertex set `V` of `n` vertices. In the birth-death
Moran process on `G` in which mutants and residents both have fitness `1`, a single mutant placed
at a uniformly random vertex fixes with probability `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => 1) (fun _ => 1) = 1 / n`.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Theorem 2 (the case `r = 1`) and Section 1.4.
