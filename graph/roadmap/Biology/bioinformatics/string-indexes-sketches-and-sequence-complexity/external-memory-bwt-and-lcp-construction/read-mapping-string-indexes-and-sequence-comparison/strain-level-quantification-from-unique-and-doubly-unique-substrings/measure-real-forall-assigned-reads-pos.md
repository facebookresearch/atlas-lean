# Every sample genome is identified (Theorem 1 (i))

Let `s : ι → κ` be an injective
nonempty finite sample with abundances `p i > 0`, whose genomes have `uniqueFraction L G (s i) > 0`,
and let `X 0, …, X (n - 1)` be independent reads on a probability space, each with law
`readLaw L G s p`. For `ζ > 0` and
`n ≥ 2 * ((a + 1) + log (1 / ζ)) / (p'_min * q_min) ^ 2` with `a = Fintype.card ι`,
`p'_min = minUnnormalizedAbundance L G s p` and `q_min = minUniqueFraction L G s`, with
probability at least `1 - ζ` every sample genome `s i` is assigned at least one read.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique substrings—the error free case”, Theorem 1, part (i).
