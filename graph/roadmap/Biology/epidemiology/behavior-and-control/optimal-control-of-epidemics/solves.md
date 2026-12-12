# Solves

Integral balance laws (1)–(2). In each group `g`, write `a` and `b` for the
flows of new infections into the unvaccinated and vaccinated cohorts, respectively:
`a = S · ∑ⱼ (betaUU g j · Iⱼ + betaUV g j · Iᵛⱼ)` and
`b = Sᵛ · ∑ⱼ (betaVU g j · Iⱼ + betaVV g j · Iᵛⱼ)`. Let `v = u · S / (N − ∫₀ᵗ u)`,
with `v = 0` at exhaustion, and let `r = muU · I`, `z = muV · Iᵛ` be the two removal flows.

For each `t ≥ 0`, all six masses are nonnegative and their values are
`S = initialS + ∫₀ᵗ (−a − v)`, `I = initialI + ∫₀ᵗ (a − r)`, `R = ∫₀ᵗ r`,
`Sᵛ = ∫₀ᵗ (−b + v)`, `Iᵛ = ∫₀ᵗ (b − z)`, and `Rᵛ = ∫₀ᵗ z`.
Each integrand is interval-integrable. The initial state is `(initialS, initialI, 0, 0, 0, 0)`.
