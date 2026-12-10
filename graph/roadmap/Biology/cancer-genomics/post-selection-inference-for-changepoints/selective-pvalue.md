# Selective PValue

The upper-tail truncated-Gaussian pivot at mean `0`,
`(Φ(U / τ) - Φ(vᵀy / τ)) / (Φ(U / τ) - Φ(L / τ))`, with `τ = tau v σ`, `L = lowerBound Γ v y`
and `U = upperBound Γ v y` evaluated at the same data `y`, `Φ` the standard Gaussian CDF, and
`Φ(-∞) = 0`, `Φ(+∞) = 1` as in `endpointCDF`. Real division is totalized (`x / 0 = 0`) outside
the positive-mass, positive-scale setting.
