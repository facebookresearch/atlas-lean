# Exists unique single Switch optimal

With no running cost, maximizing the final susceptible fraction has a unique optimal
measurable control up to equality almost everywhere on `[0, T]`. It runs uncontrolled until
`τ` and applies the strongest intervention for the rest of the window. If
`x₀ ≤ 1 / (σ₀ * (1 - exp (-γ * T)))`, then `τ = 0`; otherwise `τ ∈ (0, T)` is the unique
intersection of the uncontrolled susceptible trajectory with the moving threshold
`1 / (σ₀ * (1 - exp (-γ * (T - τ))))`.

The horizon is positive, as in the finite-time optimization problem in the source.
Integral equations express the controlled dynamics for measurable controls; the choice of
control value at the switch does not affect the objective or uniqueness almost everywhere.
The supplied uncontrolled solution is the existing normalized SIR model.

## Sources

- D. I. Ketcheson, "Optimal control of an SIR epidemic through finite-time non-pharmaceutical intervention", Journal of Mathematical Biology 83 (2021), 7, Sections 2–3, Theorems 1–3, https://doi.org/10.1007/s00285-021-01628-9.
