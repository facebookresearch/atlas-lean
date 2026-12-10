# The decorated model solves the Kermack–McKendrick SIR system

If `n` solves the
age-of-infection model on `[0, T]` for every `T`, with initial fraction `x₀`, initial age density
`g` and infection rate `τ`, `0 ≤ γ`, `τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `0 < t₀`, then
`t ↦ (S(t₀ + t), I(t₀ + t), R(t₀ + t))` solves the Kermack–McKendrick SIR system with
transmission rate `β`, removal rate `γ` and population size `1`, where `S = susceptible n` and
`I` and `R` are the compartment sizes of `sirOccupancy γ` for the infective and the removed
compartment. The shift by `t₀ > 0` makes every time `t ≥ 0` an interior time `t₀ + t > 0` of
the time intervals of the model. The source's Eq. (2) prints `R' = -γ I`; the sign `R' = γ I` is
a correction derived here.

## Sources

- Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eqs. (2)–(3).
