# Bounded sesquilinear form of a spectral integral

Let `E` be a strongly countably
additive projection-valued measure on a measurable space `X` acting on a complete complex
Hilbert space `H`. For bounded measurable `f : X → ℂ`, the form `spectralIntegralForm E f`
is conjugate-linear in its first argument `h` and complex-linear in its second argument `g`.
By `scalarMeasure_apply`, the measure `μ_(g,h) = scalarMeasure E g h` satisfies
`μ_(g,h)(s) = ⟨h, E s g⟩` for every `s : Set X`.
By `spectralIntegralForm_apply`, the form evaluated at `h, g` is the integral of `f`
against `μ_(g,h)`, with the arguments in reverse order.
