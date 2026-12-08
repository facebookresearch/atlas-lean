# Posterior Residual eq conditional

For a measurable residual `e` with the standard normal law under a probability measure `P`,
covariate effects `c`, population means `tbar`, covariate values `t` and an affine term `m`, put
`μ = ∑ j, c j * (t j - tbar j) + m` and let `z = caseInd (μ + e) 0` be the case indicator. At every
outcome `ω`, `posteriorResidual μ (z ω)` is the mean of `e` under `P` conditioned on `{z = z ω}`.
