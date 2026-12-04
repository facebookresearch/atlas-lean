# Zero-inflated negative binomial law of one scVI count

For inflation probability
`π ∈ [0, 1]`, inverse dispersion `θ > 0`, expression frequency `ρ > 0` and scaling factor
`ℓ ≥ 0`, integrating out `w`, `y` and `h` from the latent triple of `geneLatentLaw` gives the
observed count `x = y 1[h = 0]` the zero-inflated negative binomial law with inflation `π`, size
`θ` and negative-binomial mean `μ = ℓ ρ` (`zinbMeasure`): the mixture
`π δ₀ + (1 - π) NB(θ, μ)`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via stochastic optimization": `p(x_{ng} ∣ z_n, ℓ_n, s_n)` is ZINB with mean `ℓ_n ρ_{ng}`, dispersion `θ_g` and zero-inflation probability `f_h^g(z_n, s_n)`.
