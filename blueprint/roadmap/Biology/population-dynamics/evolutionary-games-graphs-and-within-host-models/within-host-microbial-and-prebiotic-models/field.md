# The public-good chemostat

The right-hand side, at time `t` and state `x : Fin 5 → ℝ`
with unprocessed nutrient `S = x 0`, processed nutrient `P = x 1`, enzyme `E = x 2`, cooperator
`X₁ = x 3` and cheater `X₂ = x 4`, of

`S' = D(t) (S⁰(t) - S) - G(E, S)`,
  `P' = G(E, S) - (X₁ + X₂) F(P) / γ - D(t) P`,
  `E' = (1 - q) X₁ F(P) - D(t) E`,
  `X₁' = X₁ (q F(P) - D(t))`,   `X₂' = X₂ (F(P) - D(t))`,

with dilution rate `D`, inflow concentration `S⁰ = S₀` of unprocessed nutrient, processing rate
`G`, per capita uptake rate `F(P) / γ` of processed nutrient, yield `γ` and fraction `q` of the
cooperator's uptake put into growth (a quotient by `0` is `0`).

## Sources

- M. Schuster, E. Foxall, D. Finch, H. Smith and P. De Leenheer, "Tragedy of the commons in the chemostat", PLoS ONE 12 (2017) e0186119, Results, Eqs. (1)–(5).
