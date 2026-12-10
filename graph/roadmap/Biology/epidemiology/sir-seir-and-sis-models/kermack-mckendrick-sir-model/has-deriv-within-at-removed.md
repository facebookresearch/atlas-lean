# Removed equation of the SIR case

If `n` solves the age-of-infection model on `[0, T]`
with initial fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ γ`,
`τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `t ∈ [0, T]`, then
`R(t) = compartmentSize n (sirOccupancy γ) t removed` has derivative `γ I(t)` at `t` within
`[0, T]`, where `I(t) = compartmentSize n (sirOccupancy γ) t infective`. The source's Eq. (2)
prints `-γ I`; the sign `+γ I` is a correction derived here.

## Sources

- Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (2).
