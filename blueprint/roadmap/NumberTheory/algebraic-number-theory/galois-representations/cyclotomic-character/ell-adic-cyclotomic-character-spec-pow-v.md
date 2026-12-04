# Ell Adic Cyclotomic Character spec pow val

Equivariance of `a ↦ ζ ^ a` from `ℤ/ℓ^mℤ(1)` to the `ℓ ^ m`-th roots of unity: for a prime
`ℓ` with `(ℓ : k) ≠ 0`, `σ ∈ G_k`, an element `ζ` of the algebraic closure with
`ζ ^ ℓ ^ m = 1` and `a ∈ ℤ/ℓ^mℤ`, `σ (ζ ^ a) = ζ ^ (χ_ℓ(σ) a)`, where `χ_ℓ(σ)` acts through its
residue modulo `ℓ ^ m` and the exponents are taken as natural-number representatives.

Page `af_04b38c0b2968aca1898d6fbe`: "a choice of ... primitive `ℓ^m`-th roots of unity ...
gives isomorphisms `ℤ/ℓ^mℤ(1) ≅ μ_{ℓ^m}`, `1 ↦ ζ_{ℓ^m}`". Only equivariance is stated; for a
primitive `ℓ ^ m`-th root of unity `ζ`, the bijectivity of `a ↦ ζ ^ a` is Mathlib's
`IsPrimitiveRoot.zmodEquivZPowers`.
