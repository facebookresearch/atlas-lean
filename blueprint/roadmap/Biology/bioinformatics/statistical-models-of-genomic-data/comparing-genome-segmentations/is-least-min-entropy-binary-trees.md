# Interval recurrence for optimal binary coding trees (Eq. (5))

Let the entries of `X` be
nonnegative and `2 ≤ k ≤ b - a`, and write `S(a, b, k)` for
`minEntropy X a (binaryTrees (b - a) k)`, the minimum entropy of a binary coding tree of the
bins `a ≤ i < b` with `k` leaves. Then `S(a, b, k)` is the least value of
`S(a, c, k₁) + S(c, b, k - k₁) + H_l + H_r` over the splits with `a < c < b`, `1 ≤ k₁ < k`,
`k₁ ≤ c - a` and `k - k₁ ≤ b - c`, where `H_l = nodeEntropy X (bins n a c) (bins n a b)` and
`H_r = nodeEntropy X (bins n c b) (bins n a b)` are the entropies of the two children of the
root.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq. (5) and Theorem 1.
