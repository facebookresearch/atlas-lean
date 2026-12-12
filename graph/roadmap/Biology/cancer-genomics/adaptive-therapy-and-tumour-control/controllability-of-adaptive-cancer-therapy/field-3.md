# The vector field of the glioma model

States are `x : Fin 7 → ℝ` with glial cells
`g₁ = x 0`, sensitive glioma cells `g₂ = x 1`, resistant glioma cells `g₃ = x 2`, endothelial
cells `g₄ = x 3`, neurons `g₅ = x 4`, chemotherapy agent `q = x 5` and anti-angiogenic agent
`y = x 6`. With the Heaviside function `F = (Ioi 0).indicator 1` (`F s = 1` for `s > 0` and
`F s = 0` for `s ≤ 0`) and `g₁' = glialRate x`, the field is

* `g₂' = p₂ g₂ (1 - (g₂ + g₃) / (1 + τ g₄)) - β₂ g₁ g₂ - u F(q) g₂ - ρ F(y) g₂ - k₂` with
  `k₂ = d₂(g₄, y) g₂ q / (a₂ + g₂)`,
* `g₃' = p₃ g₃ (1 - (g₂ + g₃) / (1 + τ g₄)) - β₃ g₁ g₃ + u F(q) g₂ - ρ F(y) g₃`,
* `g₄' = μ (g₂ + g₃) + p₄ g₄ (1 - g₄) - d₄ g₄ y / (a₄ + g₄)`,
* `g₅' = α g₁' F(-g₁') g₅ - d₅(g₄, y) g₅ q / (a₅ + g₅)`,
* `q' = φ - (ψ + c₁ g₁ / (a₁ + g₁) + c₂ g₂ / (a₂ + g₂) + c₅ g₅ / (a₅ + g₅)) q`,
* `y' = δ - (γ + c₄ g₄ / (a₄ + g₄)) y`.

Division by zero gives `0`.

## Sources

- L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023), Section 2, system (3) and the Heaviside function (2).
