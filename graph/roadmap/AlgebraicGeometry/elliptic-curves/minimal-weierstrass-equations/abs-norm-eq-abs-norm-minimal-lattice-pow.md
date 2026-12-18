# The norm form

For `Δ_W ≠ 0`,
`|N_{L/ℚ}(Δ_W)| = N(𝔞_W) ^ 12 · N(Δ_{W/L})`, with `N(𝔞_W)` the absolute norm of the fractional
ideal `𝔞_W` (Mathlib's `FractionalIdeal.absNorm`) and `N(Δ_{W/L}) = #(𝓞 L / Δ_{W/L})`.

This is the norm of `WeierstrassCurve.spanSingleton_Δ_eq_minimalLattice_pow_mul`, using
Mathlib's `FractionalIdeal.absNorm_span_singleton`. It is the shape of the formula
`#(L_𝒪 / 𝒪 ℓ) = ∏_v ‖ℓ‖_v⁻¹` for an `𝒪`-form `L_𝒪` of a line (P. Deligne, Séminaire Bourbaki,
exposé 616, 1985, §1.1, pp. 25–26) for `ℓ = Δ_W α_W ^ 12`; only the displayed identity of rational
numbers is proved here.
