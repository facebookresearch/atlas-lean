# The expected latent scatter

For `n` matched columns it is `S = nV + MMᵀ`,
where `Σ = WWᵀ + diag(ψ)`, `A = WᵀΣ⁻¹`, `V = I − AW`, and `M = AX`. A single column with posterior
mean `mⱼ` contributes `V + mⱼ mⱼᵀ`. The sum is not divided by `n`. Equation (12) of the source
prints `E[Z*Z*ᵀ | X]` with a single covariance term; for the sum over `n` independent columns the
covariance occurs `n` times, as `condExp_scatter_given_array` proves.
