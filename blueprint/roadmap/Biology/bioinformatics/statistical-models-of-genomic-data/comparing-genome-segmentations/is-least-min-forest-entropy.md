# Interval recurrence for children of bounded height (Eq. (6))

Let the entries of `X` be
nonnegative, `a < b`, `bins n a b ⊆ P`, and let some list of children of width `b - a` with `k`
leaves in total and heights at most `h` exist. Write `G(c, k₁)` for
`minEntropy X a (heightTrees (c - a) k₁ h)` and `F(c, k')` for
`minForestEntropy X P c (heightForests (b - c) k' h)`. Then
`minForestEntropy X P a (heightForests (b - a) k h)` is the least value of
`nodeEntropy X (bins n a c) P + G(c, k₁) + F(c, k - k₁)` over the first children coding
`a ≤ i < c` with `k₁` leaves, where `a < c ≤ b`, `1 ≤ k₁ ≤ k`, and coding trees and child lists
with these parameters exist; `c = b` is the case of a single child.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq. (6) and Theorem 2.
