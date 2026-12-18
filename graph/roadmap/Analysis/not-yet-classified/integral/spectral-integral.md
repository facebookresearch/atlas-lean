# Bounded operator integral of a measurable function

Let `E` be a strongly
countably additive projection-valued measure on a measurable space `X` acting on a complete
complex Hilbert space `H`. For bounded measurable `f : X → ℂ`, the bounded complex-linear
operator `T = spectralIntegral E f` satisfies `⟨h, T g⟩ = ∫ f dμ_(g,h)` for all `g, h : H`,
where `μ_(g,h) = scalarMeasure E g h`. This is `inner_spectralIntegral_apply` with the inner
product linear in the second argument. These coefficients determine `T` uniquely.
