# Cluster-level relationship matrix

For an assignment `c` of individuals to clusters and
a relationship matrix `A` of the individuals,
`K_mn = (1 / (N_m N_n)) ∑_{i ∈ c_m} ∑_{i' ∈ c_n} A_{ii'}`, the average of `A` over the pairs of
individuals of clusters `m` and `n`. A cluster with no individuals has a zero row and column.

## Sources

- A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional selection across West Eurasia", Nature 654 (2026), Methods, "Covariance structure for the GLMM", Eq. (3).
