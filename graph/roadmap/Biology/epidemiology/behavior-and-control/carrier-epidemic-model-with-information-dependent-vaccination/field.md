# Vector field of the carrier model with information-dependent vaccination

For the state
`x = (S, V, C, I, R, M)` (`x 0 = S` susceptible, `x 1 = V` vaccinated, `x 2 = C` carriers,
`x 3 = I` infectious, `x 4 = R` recovered, `x 5 = M` information index), with total population
`N = S + V + C + I + R` and force of infection `λ = β (ε C + I) / N`, the right-hand side of

`S' = Λ - λ S - (ν₀ + b M) S + φ R - μ S`,   `V' = (ν₀ + b M) S - μ V`,
  `C' = λ S - (σ + δ + μ) C`,   `I' = σ C - (ρ + μ + d) I`,
  `R' = δ C + ρ I - (φ + μ) R`,   `M' = a (k I - M)`.

Lean's convention `a / 0 = 0` applies when `N = 0`.

## Sources

- Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748, model (10) with the force of infection (2).
