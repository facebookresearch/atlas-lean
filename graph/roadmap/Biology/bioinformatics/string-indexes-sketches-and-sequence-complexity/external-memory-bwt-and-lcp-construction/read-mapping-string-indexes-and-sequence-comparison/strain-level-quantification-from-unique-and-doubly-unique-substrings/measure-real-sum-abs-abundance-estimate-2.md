# Error bound for a given number of reads (Theorem 1 (iii))

Let `s : ι → κ` be an
injective nonempty finite sample with abundances `p i ≥ 0`, whose genomes have
`uniqueFraction L G (s i) > 0`, and let `X 0, …, X (n - 1)` be `n ≥ 1` independent reads on a
probability space, each with law `readLaw L G s p`. For `0 < ζ ≤ 1`, with probability at least
`1 - ζ` the estimates satisfy
`∑ i, |p̂_i - p'_i| ≤ √(2 * (log (1 / ζ) + (a + 1)) / (n * q_min ^ 2))`, where
`a = Fintype.card ι` and `q_min = minUniqueFraction L G s`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique substrings—the error free case”, Theorem 1, part (iii).
