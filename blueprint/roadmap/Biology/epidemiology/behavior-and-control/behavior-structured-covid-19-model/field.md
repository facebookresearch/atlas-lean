# Vector field of the home-quarantine COVID-19 model

For the state
`x = (S, Q, E, A, I, D, R)` (`x 0 = S` susceptible, `x 1 = Q` home-quarantined, `x 2 = E` exposed,
`x 3 = A` asymptomatic infectious, `x 4 = I` symptomatic infectious, `x 5 = D` diagnosed,
`x 6 = R` recovered), the right-hand side of

`S' = -β S (I + θ A) - p S + ℓ Q`,   `Q' = p S - ℓ Q`,   `E' = β S (I + θ A) - σ E`,
  `A' = σ (1 - ρ) E - ε_A A - γ_A A`,   `I' = σ ρ E - γ_I I - d_I I - ε_I I`,
  `D' = ε_A A + ε_I I - d_D D - γ_D D`,   `R' = γ_A A + γ_I I + γ_D D`.

Diagnosed individuals do not transmit: `D` does not enter the incidence `β S (I + θ A)`.

## Sources

- J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, model (2.1) (the source writes `λ` for `ℓ`).
