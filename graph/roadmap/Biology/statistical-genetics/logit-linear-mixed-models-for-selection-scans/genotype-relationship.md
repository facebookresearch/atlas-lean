# Genetic relationship matrix of a time transect

For genotypes `G_ik` of `N` individuals
at `M` SNPs and allele frequencies `f_k`,
`A_{ii'} = (1/M) ∑_k (G_ik - 2 f_k)(G_i'k - 2 f_k) / (2 f_k (1 - f_k))`. A SNP with
`f_k ∈ {0, 1}` contributes `0` (`x / 0 = 0`), and `A = 0` when `M = 0`.

## Sources

- A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional selection across West Eurasia", Nature 654 (2026), Methods, "Covariance structure for the GLMM", Eq. (4).
