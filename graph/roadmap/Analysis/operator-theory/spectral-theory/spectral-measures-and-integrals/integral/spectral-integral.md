# Bounded operator integral of a measurable function

Let `E` be a strongly
countably additive projection-valued measure on a measurable space `X` acting on a complete
complex Hilbert space `H`. For bounded measurable `f : X → ℂ`, let `T = spectralIntegral E f`.
By `inner_spectralIntegral_apply`, this bounded complex-linear operator satisfies
`⟨h, T g⟩ = ∫ f dμ_(g,h)` for all `g, h : H`, where `μ_(g,h) = scalarMeasure E g h`.
For every `s : Set X`, `scalarMeasure_apply` gives `μ_(g,h)(s) = ⟨h, E s g⟩`. The inner
product is linear in its second argument. These coefficients determine `T` uniquely.
