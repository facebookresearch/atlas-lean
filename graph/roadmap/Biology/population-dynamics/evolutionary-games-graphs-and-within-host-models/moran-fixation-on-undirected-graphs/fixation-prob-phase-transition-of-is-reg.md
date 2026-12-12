# Phase transition of the birth-death Moran process on connected regular graphs

For a
finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, write `f_{G,r}` for
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`, the average over the vertices `v` of
the probability that a mutant of fitness `r` placed at `v`, among residents of fitness `1`, takes
over `V`; and, for a mutant set `S`, write `extinctionProbFrom G (fun _ => r) (fun _ => 1) S` for
the limit as `m → ∞` of the probability that no mutant is left after `m` steps from `S`.
Logarithms are natural. Then, on the connected graphs `G` that are regular of some degree `k`:

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, whenever `n ≥ N`, the mutants
   of fitness `r'` started from a mutant set `S` with `|S| ≤ 1` die out with probability at least
   `1 - exp (-exp (C (log n)^{1/3}))`;
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` whenever `n ≥ N`;
3. for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that, whenever `n ≥ N`, `f_{G,r} < 1 / n^C`
   if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if `r > 1`.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Section 1.2, where the fixation probability `(1 - 1/r) / (1 - 1/r^n)` of a single mutant on a connected regular graph gives the three regimes; the bounds in the form of Theorems 42, 43 and 2 are derived here from `BdDbMoran.fixationProbFrom_birthDeath_eq_moranFixation`.
