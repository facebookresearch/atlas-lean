# Integrating out the latent triples of one scVI cell

For batch `s`, latent state `z` and
scaling factor `ℓ ≥ 0`, the observed count vector `x_g = y_g 1[h_g = 0]` of the conditional
latent law `latentKernel` has the closed-form likelihood `zinbLikelihood`: the genes are
independent and gene `g` is zero-inflated negative binomial with inflation `π_g`, inverse
dispersion `θ_g` and mean `ℓ ρ_g`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic model" and "Fast inference via stochastic optimization".
