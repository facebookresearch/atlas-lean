# Control reproduction number of the home-quarantine COVID-19 model at a susceptible level

**Control reproduction number of the home-quarantine COVID-19 model at a susceptible
level** `S`:

`R_c(S) = (β θ (1 - ρ) / (ε_A + γ_A) + β ρ / (γ_I + d_I + ε_I)) S`.

In the source's notation, the control reproduction number (2.2) is `R_c⁰ = R_c(S₀)` at the
infection-free susceptible level `S₀`, and the effective control reproduction number (2.3) is
`R_c(t) = R_c(S(t))` at the susceptible level `S(t)` of a solution. Lean's convention `a / 0 = 0`
applies.

## Sources

- J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, (2.2) and (2.3).
