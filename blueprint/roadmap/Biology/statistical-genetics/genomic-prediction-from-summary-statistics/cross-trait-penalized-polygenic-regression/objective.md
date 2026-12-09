# Objective

The cross-trait penalized least-squares objective: the sum over the individual-level
traits `k` of `traitObjective d p lam1 k (β k)` (the residual sum of squares divided by `2
n_k` plus the sparsity penalty of trait `k`'s coefficients), plus the cross-trait penalty
`crossTraitPenalty d lam2 β`.
