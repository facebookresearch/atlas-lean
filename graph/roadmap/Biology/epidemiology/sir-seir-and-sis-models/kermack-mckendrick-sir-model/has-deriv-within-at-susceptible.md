# Susceptible equation of the SIR case

If `n` solves the age-of-infection model on
`[0, T]` with initial fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ γ`,
`τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `t ∈ [0, T]`, then `S = susceptible n` has
derivative `-β S(t) I(t)` at `t` within `[0, T]`, where
`I(t) = compartmentSize n (sirOccupancy γ) t infective`.

## Sources

- Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (2).
