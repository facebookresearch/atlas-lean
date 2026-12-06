# The scVI count vector given the latent state is independent zero-inflated negative binomial

**The scVI count vector given the latent state is independent zero-inflated negative
binomial.** In the joint law `cellLaw` of the scVI hierarchy for batch `s`
(`z ∼ N(0, I_d)`, `ℓ ∼ LogNormal(ℓ_μ, ℓ_σ²)`, `ρ = f_w(z, s)`, `w_g ∼ Gamma(shape θ_g,
mean ρ_g)`, `y_g ∣ w_g ∼ Poisson(ℓ w_g)`, `h_g ∼ Bernoulli(f_h^g(z, s))`, `x_g = y_g 1[h_g = 0]`),
the regular conditional law of the count vector `x` given `(z, ℓ)` is, for almost every
`(z, ℓ)` under the prior, the closed-form likelihood `zinbLikelihood`: the genes are
independent and `x_g` is zero-inflated negative binomial with inflation `f_h^g(z, s)`, inverse
dispersion `θ_g` and mean `ℓ ρ_g`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic model" and "Fast inference via stochastic optimization".
