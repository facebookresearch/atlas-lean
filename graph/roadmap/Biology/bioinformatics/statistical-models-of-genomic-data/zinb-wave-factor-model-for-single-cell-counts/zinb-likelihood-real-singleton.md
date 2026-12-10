# Mass of a count vector under the scVI likelihood

For batch `s`, latent state `z`,
scaling factor `ℓ ≥ 0` and a count vector `x`, `p(x ∣ z, ℓ, s)` is the product over genes of
`(if x_g = 0 then π_g else 0) + (1 - π_g) NB(x_g; θ_g, ℓ ρ_g)`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via stochastic optimization".
