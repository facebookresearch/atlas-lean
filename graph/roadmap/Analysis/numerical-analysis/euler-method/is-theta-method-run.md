# Is Theta Method Run

A sequence `u : Fin (N + 1) → ℝ` is a classical scalar θ-method run for the field
`f : ℝ → ℝ → ℝ` exactly when `0 ≤ θ ≤ 1`, `t₀ < tEnd`, `0 < N`, `u 0 = y₀`, and for every
`n : Fin N` the consecutive states satisfy `IsThetaStep` at time `t₀ + n * h` with step `h`,
where `h = (tEnd - t₀) / N`. This specifies which sequences are runs without asserting
existence or uniqueness.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16) and the prescribed initial value; the finite-state encoding is defined here.
