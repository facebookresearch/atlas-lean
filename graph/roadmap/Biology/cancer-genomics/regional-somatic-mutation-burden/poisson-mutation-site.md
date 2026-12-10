# Mutation positions of a Poisson process

For a counting process `N : ℝ≥0 → Ω → ℕ` whose
points are the mutations along a chromosome (positions in bases from the origin `0`),
`poissonMutationSite N k ω` is the position of the `(k + 1)`-th point, the first time
`PoissonProcess.hittingTime N (k + 1) ω` at which the path of `N` reaches `k + 1`; so the
`k`-th mutation, counted from `0`, is at `poissonMutationSite N k ω`. When the path never
reaches `k + 1`, the hitting time, an infimum over the empty set, is `0`.

## Sources

- J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4.
