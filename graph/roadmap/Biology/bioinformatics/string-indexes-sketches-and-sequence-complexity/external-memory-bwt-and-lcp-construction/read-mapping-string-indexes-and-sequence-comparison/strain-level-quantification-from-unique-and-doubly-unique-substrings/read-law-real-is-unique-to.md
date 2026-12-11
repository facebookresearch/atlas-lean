# Probability that a read is assigned to a sample genome

For an injective sample
`s : ι → κ` with nonnegative abundances `p` and a sample index `i`, a read drawn from
`readLaw L G s p` has an `L`-mer unique to `G (s i)` with probability
`unnormalizedAbundance L G s p i * uniqueFraction L G (s i)`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (a read is assigned to `s_i` when it contains a unique `L`-mer of `s_i`).
