# The fixation and extinction bounds of the birth-death Moran process imply its trichotomy

For a finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, write `f_{G,r}` for
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`, the average over the vertices `v` of
the probability that a mutant of fitness `r` placed at `v`, among residents of fitness `1`, takes
over `V`; and, for a mutant set `S`, write `extinctionProbFrom G (fun _ => r) (fun _ => 1) S` for
the limit as `m → ∞` of the probability that no mutant is left after `m` steps from `S`.
Logarithms are natural. Suppose that

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, for every connected `G` with
   `n ≥ N` and every mutant set `S` with `|S| ≤ 1`, the mutants of fitness `r'` started from `S`
   die out with probability at least `1 - exp (-exp (C (log n)^{1/3}))`, and
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` for every connected `G` with `n ≥ N`.

Then for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that every connected `G` with `n ≥ N` has
`f_{G,r} < 1 / n^C` if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if
`r > 1`.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Section 4.3, which derives Theorem 2 from Theorems 42 and 43 and the value `f_{G,1} = 1/n`; the deduction is written out here, with `fixationProb_one` for `r = 1`.
