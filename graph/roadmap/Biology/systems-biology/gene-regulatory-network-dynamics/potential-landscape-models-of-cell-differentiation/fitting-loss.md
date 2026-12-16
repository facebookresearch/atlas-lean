# Fitting Loss

The loss `∑ᵢ₌₁ⁿ W₂(ρ̂(tᵢ), ρ_Ψ(tᵢ))² + τ ∑ⱼ Ψ(xⱼ) / σ²`, as an extended real: for each of
the `n` observation times after the initial snapshot, the squared quadratic Wasserstein distance
between the observed law `ρ̂(tᵢ)` and the law `ρ_Ψ(tᵢ)` predicted from the previous time, plus
`τ / σ²` times the sum of `Ψ` over the cells `xⱼ` of the final snapshot. An infinite transport
cost gives `+∞`.
