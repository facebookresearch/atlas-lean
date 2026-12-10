# EBCMCore

EBCM in integrated form. `Θ` is continuous on `[0, ∞)` with `Θ 0 = 1` and values
in `[0, 1]`. The incidence measures `B` and `C` vanish on `(-∞, 0)` with
`B univ ≤ 1` and `C univ ≤ 1`, and the hazards are integrable against the age measures
for almost every `t ≥ 0`. For `t ≥ 0`, the fluxes are interval integrable and
`Θ t = 1 - ∫ s in 0..t, edgeFlux τ q B s`, `B (Icc 0 t) = 1 - z * G₁ p (Θ t)`,
`S t = z * G₀ p (Θ t)`, `C (Icc 0 t) = 1 - S t`,
`I t = (ageMeasure (survival q) C t).real univ`,
and `R t = ∫ s in 0..t, recoveryFlux q C s`.
