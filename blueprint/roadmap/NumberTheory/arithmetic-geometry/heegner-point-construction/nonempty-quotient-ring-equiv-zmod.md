# The quotient of `ℤ + n 𝓞_K` by `𝒩 ∩ (ℤ + n 𝓞_K)`

Let `K` be a number field, `n` a natural
number and `𝒩` an ideal of `𝓞 K` such that `𝓞 K ⧸ 𝒩` is additively cyclic, with
`N = Nat.card (𝓞 K ⧸ 𝒩)` (so `N = 0` in the infinite cyclic case). Then the preimage `𝒩_n` of `𝒩`
in the subalgebra `𝒪_n = ℤ + n 𝓞 K` (`NumberField.orderOfConductor`) satisfies
`𝒪_n ⧸ 𝒩_n ≃+* ZMod N`. No hypothesis on `n` or `N` is needed; this is
`Ideal.nonempty_quotient_comap_ringEquiv_zmod` for the inclusion `𝒪_n → 𝓞 K`.
