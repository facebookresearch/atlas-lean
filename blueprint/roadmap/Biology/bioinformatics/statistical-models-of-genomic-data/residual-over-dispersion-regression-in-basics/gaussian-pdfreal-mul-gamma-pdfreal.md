# Conjugate update of the mixing precision

For an integer number of degrees of freedom
`η ≥ 1`, scale `σ² > 0`, a residual value `e` and a precision `λ > 0`, the density of
`N(0, σ²/λ)` at `e` times the `Gamma(η/2, η/2)` density at `λ` equals `c(e)` times the
`Gamma((η + 1)/2, (η + e²/σ²)/2)` density at `λ` (shape, rate), with
`c(e) = Γ((η + 1)/2) / (√(η π σ²) Γ(η/2)) · (1 + e²/(η σ²))^{-(η+1)/2}` free of `λ`. This is a
pointwise identity of densities at each `λ > 0`: as a function of `λ`, the Gaussian likelihood
of `e` times the gamma prior density is proportional to the
`Gamma((η + 1)/2, (η + e²/σ²)/2)` density, the conjugate form of the update of `λ` given `e`;
no conditional law is formed as a measure here.
