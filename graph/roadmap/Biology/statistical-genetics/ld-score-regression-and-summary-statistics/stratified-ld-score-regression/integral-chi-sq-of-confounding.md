# Stratified LD-score regression with a confounding term

**Stratified LD-score regression with a confounding term** (Gazal et al. 2017, Eq. (1)): if the
per-SNP effect variances are linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`,
the genotype matrix is standardized, `N ≠ 0`, and the noise variance is written `σ²_e = N b + 1`,
then for every SNP `j`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1`, where
`ℓ(j, c) = ∑_k a_{kc} r_{jk}²` is the annotation LD score.
