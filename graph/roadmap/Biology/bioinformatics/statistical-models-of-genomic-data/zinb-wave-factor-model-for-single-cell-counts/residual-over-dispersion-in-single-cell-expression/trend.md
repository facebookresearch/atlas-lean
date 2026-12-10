# Mean–dispersion trend

For intercept `α₀`, slope `α₁`, `L` coefficients `β_l` and fixed
centres `m_l` and widths `h_l`, the trend on mean expression `μ > 0` is
`f(μ) = α₀ + α₁ log μ + ∑_{l=1}^{L} β_l exp(-½ ((log μ - m_l) / h_l)²)`: a linear term in `log μ`
plus `L` Gaussian radial basis functions of `log μ`. For `μ ≤ 0` it uses `Real.log`'s values
`log 0 = 0` and `log μ = log |μ|`.
