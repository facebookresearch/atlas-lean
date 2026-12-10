# Vector field of the SIR model with two behavioral susceptible classes

For the state
`x = (S₁, S₂, I_s, I_a, R)` (`x 0 = S₁`, `x 1 = S₂`, `x 2 = I_s`, `x 3 = I_a`, `x 4 = R`) of a
population of size `N`, with transmission rates `β₁` and `β₂` of the two susceptible classes,
probability `p` that an infection is symptomatic, rate `γ` at which asymptomatic cases become
symptomatic and recovery rate `κ`, the right-hand side of

`S₁' = -β₁ (S₁/N) (I_a + I_s)`,   `S₂' = -β₂ (S₂/N) (I_a + I_s)`,
  `I_s' = p (β₁ S₁/N + β₂ S₂/N) (I_a + I_s) + γ I_a - κ I_s`,
  `I_a' = (1 - p) (β₁ S₁/N + β₂ S₂/N) (I_a + I_s) - (γ + κ) I_a`,   `R' = κ (I_a + I_s)`.

Lean's convention `a / 0 = 0` applies when `N = 0`.

## Sources

- Allen, Heller and Pons, Spora 8 (2022) 38–55, model (MA) in Section 2 of arXiv:2207.08999v2 (the source writes `λ` for `p`).
