# Shared Scale Weight

The unnormalized weight `x ↦ x^(a − 1 − c_j/2) exp(−δ_j x − s_j / (2x))` for `x > 0` (and `0`
otherwise), where `c_j` counts the population SNPs mapped to global SNP `j` (the populations
containing `j` when the maps are injective) and `s_j` sums `N_k β_kl² / σ_k²` over them: a
generalized inverse Gaussian kernel. `prsCSx_specification` states that it is the full conditional
of the shared `ψ_j`.
