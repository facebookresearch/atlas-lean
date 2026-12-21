# Controlled SIR trajectory

`(x, y)` solves the controlled SIR system
`x' = -γ σ(t) x y`, `y' = γ σ(t) x y - γ y` on `[0, T]` in integral (Carathéodory) form: `x` and
`y` are continuous on `[0, T]` and, for every `t ∈ [0, T]`,
`x(t) = x(0) - ∫₀ᵗ γ σ x y` and `y(t) = y(0) + ∫₀ᵗ (γ σ x y - γ y)`. These are Lean interval
integrals, which are `0` when the integrand is not integrable on `(0, t]`. No condition is
imposed outside `[0, T]`.

## Sources

- Ketcheson, J. Math. Biol. 83 (2021) 7, Section 1, Eq. (2).
