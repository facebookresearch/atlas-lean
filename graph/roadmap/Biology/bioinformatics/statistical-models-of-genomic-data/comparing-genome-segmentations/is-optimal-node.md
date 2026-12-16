# Optimal trees from optimal subtrees at a minimizing split

Let the entries of `X` be
nonnegative, let `l` be optimal, placed at `a`, among binary coding trees of width `c - a` with
`k₁` leaves, let `r` be optimal, placed at `c`, among binary coding trees of width `b - c` with
`k - k₁` leaves, and let the split `(c, k₁)` attain the recurrence of
`isLeast_minEntropy_binaryTrees`, that is
`S(a, c, k₁) + S(c, b, k - k₁) + H_l + H_r = S(a, b, k)`, with
`S(a', b', k') = minEntropy X a' (binaryTrees (b' - a') k')`,
`H_l = nodeEntropy X (bins n a c) (bins n a b)` and
`H_r = nodeEntropy X (bins n c b) (bins n a b)`. Then the node with children `l` and `r` is
optimal, placed at `a`, among all coding trees of width `b - a` with `k` leaves.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq. (5) and Theorem 1.
