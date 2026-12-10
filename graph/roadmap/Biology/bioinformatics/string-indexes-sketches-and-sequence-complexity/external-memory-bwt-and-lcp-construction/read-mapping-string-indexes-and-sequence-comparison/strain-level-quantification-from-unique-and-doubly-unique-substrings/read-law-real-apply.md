# Probability of a set of reads

For nonnegative abundances `p` and a set `S` of read
coordinates, the probability of `S` under `readLaw L G s p` is the sum of
`p i / lmerMass L G s p` over the coordinates `(i, j) ∈ S` with `j < numLmers L (G (s i))`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the sampling of reads).
