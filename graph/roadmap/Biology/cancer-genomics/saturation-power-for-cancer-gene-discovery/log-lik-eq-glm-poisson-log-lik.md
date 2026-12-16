# The model is a Poisson regression with offsets `log L`

If every cell has a site, the
log-likelihood of `θ` is the canonical Poisson log-likelihood `GLM.poissonLogLik` of the
counts with design matrix `design`, offsets `offset L` and coefficients `coef θ`, whose linear
predictor is `log L c + log (t r_i) + log ω_k = log μ c`.

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Poisson framework".
