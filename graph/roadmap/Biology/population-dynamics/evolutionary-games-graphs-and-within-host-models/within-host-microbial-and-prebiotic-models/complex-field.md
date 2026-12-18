# The public-good chemostat with an enzyme–substrate complex

The right-hand side, at time
`t` and state `y : Fin 6 → ℝ` with unprocessed nutrient `s = y 0`, processed nutrient `p = y 1`,
free enzyme `e = y 2`, complex `c = y 3`, cooperator `x₁ = y 4` and cheater `x₂ = y 5`, of

`s' = D(t) (S⁰(t) - s) - k_on e s + k_off c`,
  `p' = k_cat c - (x₁ + x₂) f(p) - D(t) p`,
  `e' = (1 - q) x₁ f(p) - k_on e s + k_off c + k_cat c - D(t) e`,
  `c' = k_on e s - k_off c - k_cat c - D(t) c`,
  `x₁' = x₁ (q f(p) - D(t))`,   `x₂' = x₂ (f(p) - D(t))`:

the reactions `S + E ⇌ C → P + E`, with mass-action rate constants `k_on = kOn` and
`k_off = kOff` for the first and `k_cat = kCat` for the second, which Schuster, Foxall, Finch,
Smith and De Leenheer write `k₁`, `k₋₁` and `k₂`. The variables are their scaled ones (S1
Appendix): with the yield `γ` and the uptake function `F` of `field`, `s = S`, `p = P`,
`e = E / γ`, `xᵢ = Xᵢ / γ` and `f(p) = F(p)`.

## Sources

- M. Schuster, E. Foxall, D. Finch, H. Smith and P. De Leenheer, "Tragedy of the commons in the chemostat", PLoS ONE 12 (2017) e0186119, Results, Eqs. (6)–(11), and S1 Appendix (the scaling).
