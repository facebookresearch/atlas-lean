# `𝒩 ∩ (ℤ + n 𝓞_K)` is invertible

Let `K` be a number field, `N ≥ 1` and `𝒩` an ideal of
`𝓞 K` with `Nat.card (𝓞 K ⧸ 𝒩) = N`, and let `n` be a natural number prime to `N`. Then the
preimage `𝒩_n` of `𝒩` in the subalgebra `𝒪_n = ℤ + n 𝓞 K` (`NumberField.orderOfConductor`) is a
unit in the monoid of fractional ideals of `𝒪_n` in `K`. No cyclicity is needed. For `n = 0`
coprimality forces `N = 1`, so `𝒩 = 𝓞 K` and `𝒩_n = 𝒪_n`.
