# Summary Likelihood

Summary likelihood
`∏_k (2π σ_k²)^(−N_k/2) exp(−(N_k / (2σ_k²)) (1 − 2 β_kᵀ β̂_k + β_kᵀ D_k β_k))` of summary
statistics `β̂_k` and LD matrices `D_k`, for phenotypes normalized by `∑ y_i² = N_k`. With the
empirical LD it equals the individual likelihood (stated in `prsCSx_specification`); substituting
ancestry-matched reference LD gives the reference-LD likelihood used for inference.
