# Immunity-age reinfection model: equilibria

`x` is an equilibrium (a stationary
solution) of the model of Jing, Xue and Yang (2024), eq. (1)–(2), with reinfection scale `βbar`
(the source's `β̄`), for `λ = p.infectiousFraction x`:
the right-hand sides of the equations for `S`, `E`, `A` and `I` vanish,
`Λ - β_s S λ - (α + u) S = 0`, `(β_s S + ∫₀^∞ β̄ β_{r0}(τ) r(τ) dτ) λ - (σ + u) E = 0`,
`(1 - ρ) σ E - (γ_A + u) A = 0` and `ρ σ E - (γ_I + μ + u) I = 0`; the densities `r` and
`β_{r0} r` are integrable on `(0, ∞)`; and `r` solves the stationary immunity-age equation
`∂_τ r = -(β̄ β_{r0}(τ) λ + u) r` with boundary value `r(0) = α S + γ_A A + γ_I I`, in integral
form: `r(τ) = α S + γ_A A + γ_I I - ∫₀^τ (β̄ β_{r0}(h) λ + u) r(h) dh` for every `τ ≥ 0`. No sign
condition is imposed on `x`.

## Sources

- S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint arXiv:2406.01957), eq. (1)–(2) and §2.
