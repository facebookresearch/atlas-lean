# Immunity-age reinfection model: weighted infectious fraction

The weighted infectious
fraction `λ = (θ E + ε A + I) / N` of a state, `N` its total population (with Lean's convention
`x / 0 = 0` when `N = 0`). In the model, susceptible individuals are infected at rate `β_s λ`, and
immune individuals of immunity age `τ` at rate `β̄ β_{r0}(τ) λ`.

## Sources

- S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint arXiv:2406.01957), eq. (1).
