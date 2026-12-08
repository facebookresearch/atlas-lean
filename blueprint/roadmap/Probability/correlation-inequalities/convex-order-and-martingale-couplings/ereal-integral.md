# Ereal Integral

The extended-real integral of `φ` against `μ`, valued in `(-∞, ∞]`: the difference
of the lower Lebesgue integrals of the positive and negative parts,
`(∫⁻ x, ENNReal.ofReal (φ x) ∂μ).toEReal - (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ).toEReal`.
When the negative-part integral is finite this is never `-∞`; it is `+∞` exactly when
the positive-part integral is infinite.
