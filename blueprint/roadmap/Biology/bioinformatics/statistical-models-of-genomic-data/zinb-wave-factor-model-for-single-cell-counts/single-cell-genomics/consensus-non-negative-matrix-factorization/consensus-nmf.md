# Consensus NMF

Consensus NMF for gene expression programs, with supplied outputs of random-seeded NMF
and k-means. Counts are nonnegative; selected over-dispersed genes have positive sample
standard deviation and are scaled without centering. `nmf s` supplies the replicate factors
for seed `s`, with squared Frobenius error bounded by `ε s` and nonzero program rows.

Stack their unit-ℓ₂ program rows, retaining precisely those whose mean distance to the `L`
nearest other rows is strictly below `τ`, where `L = ρ R` and `0 < ρ ≤ 1`. The supplied
partition `A` has nonempty clusters with arithmetic centroids and nearest-center assignments;
ties are allowed. Consensus programs are gene-wise midpoint medians, normalized to unit ℓ₁
mass. Fit nonnegative usages per cell, normalize them to sum to one, then hold these fractions
fixed while refitting nonnegative programs per gene against all-gene TPM.

Positive median mass and positive overlap of each cell with some consensus program are
explicit admissibility conditions for the two normalizations. The latter excludes zero-mass
NNLS fits. Neighbors exclude the row itself and retain duplicate observations. An even-sized
cluster uses the average of its two middle coordinate values.

For rank assessment, `B` and `diagnosticFit` supply the unfiltered clustering and its NNLS
fit. Return their silhouette and Frobenius error. Instantiate `K = Fin k` across candidate
ranks and inspect these diagnostics together; no automatic choice of rank is prescribed.
Silhouette is `none` outside its domain of two or more occupied clusters and fewer clusters
than observations. Seeds and solver outputs are inputs; no distribution, convergence,
uniqueness, or global k-means optimum is asserted.

## Sources

- D. Kotliar, A. Veres, M. A. Nagy et al., "Identifying gene expression programs of cell-type identity and cellular activity with single-cell RNA-Seq", eLife 8 (2019), e43803, Materials and methods, "Consensus non-negative matrix factorization (cNMF)" and "Choosing the number of components", https://doi.org/10.7554/eLife.43803.
