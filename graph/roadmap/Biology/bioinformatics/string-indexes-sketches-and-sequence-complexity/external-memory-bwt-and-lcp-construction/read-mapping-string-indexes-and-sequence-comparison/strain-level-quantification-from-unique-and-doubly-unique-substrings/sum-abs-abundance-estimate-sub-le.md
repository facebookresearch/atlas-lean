# Error of the abundance estimates

For `n` reads `x`, abundances `p` and `q₀ > 0` with
`q₀ ≤ uniqueFraction L G (s i)` for every `i`, the `L¹` error `∑ i, |p̂_i - p'_i|` is at most
`(∑ i, |c_i / n - p'_i * q_i|) / q₀`, where `c_i = assignedReads L G s x i`,
`q_i = uniqueFraction L G (s i)`, `p̂_i = abundanceEstimate L G s x i` and
`p'_i = unnormalizedAbundance L G s p i`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1, parts (ii) and (iii) (`p̂_i = c_i / q_i n`).
