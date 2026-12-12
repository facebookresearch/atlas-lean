# Weak time derivative in the `H⁻¹` sense

`u'` is a weak derivative `∂ₜ u` of `u` when
`(t, x) ↦ u t x` is locally integrable on `(0, T) × U` and
`∬ u ∂ₜψ = -∫₀ᵀ u'(t)(ψ(t)) dt` over `(0, T) × U` for every `ψ ∈ C_c^∞((0, T) × U)`
(`IsCylinderTestFunction`), with `t ↦ u'(t)(ψ(t))` integrable on `(0, T)` for each such `ψ`.
This is a test identity only; dual-valuedness of `u'` (linearity, measurability) must be supplied
separately (see `MemL2Hminus1`).

## Sources

- L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2 (weak time derivatives with values in `H⁻¹(U)`).
