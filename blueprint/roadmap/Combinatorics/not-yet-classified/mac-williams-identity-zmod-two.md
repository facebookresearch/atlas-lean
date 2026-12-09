# MacWilliams identity

**MacWilliams identity** for binary linear codes. Let `C ⊆ (ZMod 2)ⁿ` be closed under addition
and let `D` be its dual code, the words orthogonal to every word of `C`. Then the Hamming weight
enumerators satisfy `#C * W_D(X) = ∑ x ∈ C, (1 + X) ^ (n - wt x) * (1 - X) ^ wt x`, where
`W_D(X) = ∑ x ∈ D, X ^ wt x` and `wt` is `hammingNorm`.
