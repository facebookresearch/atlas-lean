# SIR-NC model with imported infections

`(S, I)` solves the non-population-conserving SIR
model of Borkar and Manjunath with constant infection rate `lam` (written `λ` in the source),
removal rate `γ` and rate `ν` at which susceptibles are infected from outside the community,
for all times `t ≥ 0`: `S'(t) = -λ I(t) S(t) / (S(t) + I(t)) - ν S(t)` and
`I'(t) = λ I(t) S(t) / (S(t) + I(t)) + ν S(t) - γ I(t)`, with two-sided derivatives
(`HasDerivAt`). With Lean's convention `a / 0 = 0` the incidence `λ I S / (S + I)` is `0` when
`S + I = 0`.
