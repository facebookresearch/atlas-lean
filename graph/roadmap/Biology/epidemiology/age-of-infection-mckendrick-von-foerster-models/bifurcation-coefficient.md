# Immunity-age reinfection model: bifurcation coefficient

The source's coefficient `a`
of the quadratic nonlinearity at `(P₀, β̄*)`, eq. (3), with its misprint corrected: with `K` the
`infectivity`, `J` the `reinfectionIntegral` and `β̄*` the `criticalBeta`, `a` is `(2 u / Λ) K`
times
`β̄* J (α (σ + u) / (α + u) + γ_A (1 - ρ) σ / (γ_A + u) + γ_I ρ σ / (γ_I + μ + u))`
`- u / (α + u) (β_s + α β̄* J) (1 + (1 - ρ) σ / u + (γ_I + u) ρ σ / (u (γ_I + μ + u)))`
`- α u / (α + u) (β̄*)² K ∫₀^∞ β_{r0}(τ) e^{-u τ} ∫₀^τ β_{r0}(h) dh dτ`.
The source's eq. (3) prints the term `(γ_I + u) ρ σ / (γ_I + μ + u)`, without the factor
`1 / u`; the term here is `x̂₄ (1 + γ_I / u)` for the component `x̂₄ = ρ σ / (γ_I + μ + u)` of the
source's kernel vector `x̂` (§2).

## Sources

- S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint arXiv:2406.01957), eq. (3) and §2.
