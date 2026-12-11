# Conditional scatter given the whole array

Under independent
Gaussian column draws, conditioning on the **entire** observed array `X` gives
`E[ZZᵀ | X] = nV + MMᵀ` entrywise almost surely. Here `Σ = WWᵀ + diag(ψ)`, `A = WᵀΣ⁻¹`,
`V = I − AW`, and `M = AX`, with fixed parameters and positive noise variances. The posterior
covariance occurs once per column, including zero times for an empty array.
