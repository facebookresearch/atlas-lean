# Founding times of the type-1 families

For interarrival times `e`,
`mutationTime l₀ u₁ V₀ e i = l₀⁻¹ log (l₀ Γ_{i+1} / (u₁ V₀))`, where
`Γ_{i+1} = e 0 + ⋯ + e i` is `ProbabilityTheory.PoissonProcess.arrivalTime`; Mathlib's `log` has
`log 0 = 0` and `log (-x) = log x`.

## Sources

- H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, A two-type model and Limit theorems (type-0 to type-1 mutations at rate `u₁` from `Z₀*(t) = V₀ e^{λ₀ t}`).
