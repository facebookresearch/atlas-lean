# Compatibility with labels of length one is fixed-parameter tractable

**Compatibility with labels of length one is fixed-parameter tractable** (Theorem 6). There
are a computable function `f : ℕ → ℕ` and a polynomial-time computable function `A`
(`IsPolyTime`) from pairs of bitstrings to booleans such that, for every encoded instance `i`
over `ℕ` with labels of length one and query `s`,
`A (bitEncode i, List.replicate (f |s|) true)` decides whether `i` is compatible. This is the
padded form of fixed-parameter time of `FPTTime` with parameter `|s|`; the explicit running time
`2^{O(|s|)} O(|s|^{|s|+1} |V|² log |V|)` of the color-coding algorithm is not recorded.

## Sources

- R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate matching", arXiv:2001.01961 (2020), Section 5, Theorem 6.
