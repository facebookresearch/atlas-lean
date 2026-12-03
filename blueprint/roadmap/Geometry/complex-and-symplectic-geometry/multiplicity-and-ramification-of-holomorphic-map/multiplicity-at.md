# Multiplicity At

The multiplicity of `f : X → Y` at `p`, for `X` and `Y` charted on `ℂ`: Mathlib's
`analyticOrderNatAt` (the order of vanishing as a natural number) at `chartAt ℂ p p` of
`z ↦ F z - F (chartAt ℂ p p)`, where `F = writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f` is `f` read in the
preferred charts at `p` and `f p`. Following that convention it is `0` if `F` is constant near
`chartAt ℂ p p`, and also `0` if `F` is not analytic at `chartAt ℂ p p`.
