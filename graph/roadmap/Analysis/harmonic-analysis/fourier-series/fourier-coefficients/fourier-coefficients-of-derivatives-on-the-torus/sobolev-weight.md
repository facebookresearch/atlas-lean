# Sobolev Weight

The Sobolev weight `∑_{k ≤ s} (ρ E m)ᵏ` of order `s` at a frequency `m`, where
`E m = latticeEnergy m`, for any real `ρ`. For `ρ ≥ 0` it is comparable to the usual Sobolev
weight `(1 + ρ E m)ˢ`, lying between `2⁻ˢ (1 + ρ E m)ˢ` and `(1 + ρ E m)ˢ`
(`sobolevWeight_le_one_add_pow`, `one_add_pow_le_sobolevWeight`), and differs from it in general
for `s ≥ 2` (at `m = 0` both are `1`). For `ρ = (2π)²` and `Ψ` smooth and supported in the open
unit cube, `hasSum_weight_periodize` identifies the weighted sum of the squared moduli of the
Fourier coefficients of `periodize Ψ` with a sum of `L²` energies of derivatives of `Ψ`.
