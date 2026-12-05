# Vector field of the two-strain SIR model with vaccination

For the state
`x = (S, I₁, I₂, R)` (`x 0 = S`, `x 1 = I₁`, `x 2 = I₂`, `x 3 = R`) of a population of size `N`,
with transmission rates `β₁` (strain 1) and `β₂` (strain 2), vaccination rate `ν`, recovery rate
`γ` and immunity-loss rate `α`, the right-hand side of the integrated immunity model

`S' = -(β₁/N) S I₁ - (β₂/N) S I₂ - ν S + α R`,   `I₁' = (β₁/N) S I₁ - γ I₁`,
  `I₂' = (β₂/N) (S + R) I₂ - γ I₂`,   `R' = γ (I₁ + I₂) - (β₂/N) R I₂ + ν S - α R`.

The partially immune class `R` is protected against strain 1 only. Lean's convention `a / 0 = 0`
applies when `N = 0`.

## Sources

- Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of arXiv:2312.14997 (the source writes `λ` for the vaccination rate `ν`).
