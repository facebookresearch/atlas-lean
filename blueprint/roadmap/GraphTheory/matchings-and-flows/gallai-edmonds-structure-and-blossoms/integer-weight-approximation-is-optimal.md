# Bounded integer weights and exactness of sufficiently accurate approximations

For a finite simple graph with `n` vertices and integer edge weights in `{0, …, N}`,
every matching has weight at most `n * N / 2`, hence so does the optimum.
A `(1 - ε)`-approximate maximum weight matching is optimal if `ε < 2 / (n * N)`.
The approximation predicate includes `0 < ε < 1`. If `n * N = 0`, all matching
weights are zero; the bound still applies, and the strict reciprocal condition
has no solutions under Lean's total division convention.
The definitions above also record the unweighted convention `(1 + ε) * |M| ≥ ν(G)`.

Source version: Duan and Pettie's rounding display uses `|M*| ≤ n/2` (§2), and their scaling
algorithm assumes weights `w : E → {1, 2, …, N}` (p. 1:9). This statement extends that setting to
zero weights and an arbitrary bound `N`; for `n N > 0` the threshold follows because the integer
gap `OPT − w(M)` is at most `ε OPT ≤ ε n N / 2 < 1`.

## Sources

- R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight Matching", Journal of the ACM 61 (2014), §1 (p. 1:2) and §2 (p. 1:9); R. Duan, S. Pettie and H.-H. Su, "Scaling Algorithms for Weighted Matching in General Graphs", ACM Transactions on Algorithms 14 (2018), https://arxiv.org/abs/1411.1919.
