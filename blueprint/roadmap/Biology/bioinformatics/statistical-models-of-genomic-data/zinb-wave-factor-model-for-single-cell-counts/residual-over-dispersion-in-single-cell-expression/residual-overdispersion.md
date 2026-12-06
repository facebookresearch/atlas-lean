# Residual over-dispersion

For a mean–dispersion trend `f`, mean expression `μ` and
over-dispersion `δ > 0`, the residual over-dispersion is `ε = log δ - f(μ)`, the departure of
`log δ` from the trend at the same mean, so that `log δ = f(μ) + ε`. For `δ ≤ 0` it uses
`Real.log`'s values `log 0 = 0` and `log δ = log |δ|`.
