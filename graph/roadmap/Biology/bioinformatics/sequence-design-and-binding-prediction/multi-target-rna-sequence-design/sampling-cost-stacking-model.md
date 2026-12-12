# Complexity of multi-target sampling in the stacking model

In the stacking model for `k ≥ 1`
structures on `n` positions whose distinct base pairs have distinct left ends, given a tree
decomposition of the dependency hypergraph `G_F` of width at most `w`, the precomputation and `t`
samples cost at most `4 n k 4 ^ (w + 1) + 16 t n k`, that is `O(n k 4 ^ (w + 1) + t n k)`: sampling
is fixed-parameter tractable in the width. The partition function and the exactness of the samples
are `rootValue_design` and `backtrackProb_design`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 and Methods, "Complexity considerations".
