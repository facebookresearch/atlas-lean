# SIR-NC model

`(S, I)` solves the non-population-conserving SIR model of Borkar and
Manjunath with infection rate `lam` (written `λ` in the source) and removal rate `γ`, both
possibly depending on time, for all times `t ≥ 0`:
`S'(t) = -λ(t) I(t) S(t) / (S(t) + I(t))` and `I'(t) = λ(t) I(t) S(t) / (S(t) + I(t)) - γ(t) I(t)`,
with two-sided derivatives (`HasDerivAt`). The incidence is normalised by the current number
`S + I` of susceptible and infectious individuals; with Lean's convention `a / 0 = 0` it is `0`
when `S + I = 0`.
