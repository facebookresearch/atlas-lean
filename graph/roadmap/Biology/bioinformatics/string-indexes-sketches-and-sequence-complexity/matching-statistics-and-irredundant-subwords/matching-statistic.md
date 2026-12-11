# Matching statistics

For lists `s₁` and `s₂` and a position `i`, `matchingStatistic s₁ s₂ i`
is the matching statistic `l_{s₁}(i)` of `s₁` against `s₂`: the largest `l ≤ |s₁| - i` such that
the first `l` letters of `s₁.drop i` form an infix of `s₂`, that is, the length of the longest
subword of `s₁` starting at position `i` that also occurs in `s₂`, and `0` when no such subword is
nonempty. Positions are counted from `0`: the source's `l_{s₁}(i)`, for `1 ≤ i ≤ |s₁|`, is
`matchingStatistic s₁ s₂ (i - 1)`, and the value is `0` for `i ≥ |s₁|`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (the vector `l` and Table 1).
