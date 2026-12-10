# Trait Objective

The normalized penalized regression objective of trait `k`, with its intercept held fixed:
the residual sum of squares of `response k - intercept k` against `design k`, divided by
`2 n_k`, plus the sparsity penalty `∑ j, coefficientPenalty p lam1 (β j)` (for the Lasso,
`lam1 * ∑ j, |β j|`).
