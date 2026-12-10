# Joint Density

The product `N(x_L; μp, Σ_L) · ∏_{ℓ=1}^{L} N(x_{ℓ-1}; g_ℓ(x_ℓ; θ_ℓ), Σ_{ℓ-1})` with `x_0 = y`,
where `N(·; m, Σ)` is the multivariate Gaussian density with mean `m` and covariance `Σ`
(a probability density for positive definite `Σ`, by
`MetaMathlibExt.multivariateGaussian_eq_withDensity`).
