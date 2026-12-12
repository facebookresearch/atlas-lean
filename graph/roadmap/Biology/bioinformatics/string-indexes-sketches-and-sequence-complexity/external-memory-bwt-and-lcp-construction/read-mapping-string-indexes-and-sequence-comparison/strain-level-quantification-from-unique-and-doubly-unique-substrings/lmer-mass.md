# Normalizing constant of the read law

For a finite sample `s : ι → κ` with abundances
`p : ι → ℝ`, `lmerMass L G s p = ∑ i, p i * numLmers L (G (s i))`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the denominator `∑_{i'} p_{i'} n_{i'}^L` of `p_i'`).
