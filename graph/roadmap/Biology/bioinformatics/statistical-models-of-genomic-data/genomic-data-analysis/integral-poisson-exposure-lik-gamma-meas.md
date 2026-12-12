# The marginal law is negative binomial with mean `μ s`

For `φ > 0`, `μ > 0` and `s ≥ 0`,
mixing `Poisson(s θ)` over `θ ~ gammaMeasureOfMoments μ (φ μ²)`, the Gamma law with mean `μ` and
variance `φ μ²` (`integral_id_gammaMeasureOfMoments`, `variance_id_gammaMeasureOfMoments`; shape
`1 / φ`, rate `1 / (φ μ)`), gives `∫ e^{-s r} (s r)^y / y! dGamma(r) = negBinomialReal φ⁻¹ (μ s) y`.
So `φ` is the Gamma law's squared coefficient of variation.
