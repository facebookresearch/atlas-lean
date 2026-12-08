/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.NewformFrickeSign

/-!
# The Fricke eigenvalue of a weight-two newform on `Γ₀(N)`

For a normalized newform `f` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`),
`CuspForm.IsGamma0Newform.fricke_eigenvalue` states that the Fricke involution `W_N`
(`CuspForm.fricke`) preserves the new subspace (`CuspForm.newSubmoduleGamma0`) and that
`f ∣₂ W_N = ε f` with `ε = ±1`, together with the pointwise form
`N⁻¹ z⁻² f(-1/(Nz)) = ε f(z)`.

The preservation is `CuspForm.fricke_mem_newSubmoduleGamma0`. The eigenvalue comes from
`CuspForm.IsGamma0Newform.exists_fricke_eq_neg_smul`, which writes `f ∣₂ W_N = -δ f` with
`δ = ±1`; here `ε = -δ`. The pointwise form is `CuspForm.fricke_apply_two`.

For `ω_f = 2πi f(z) dz` and `w_N(z) = -1/(Nz)`, the pointwise form is the coefficient of `dz` in
`w_N^* ω_f = ε ω_f`, after cancelling the common factor `2πi`.

## References

* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, p. 112, `f ∣ W_Q = ±f` for the
  normalized weight-two newform `f` on `Γ₀(N)` of p. 110 and every `Q ∣ N` with
  `gcd(Q, N/Q) = 1`; the case `Q = N` is the eigenvalue statement here.
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version, (2.12) and (2.13),
  pp. 17–18: `w_N(f) = εf` with `ε = ±1` for every newform `f` of level `N`; Darmon's `w_N` is
  `-(f ∣₂ W_N)`, so his `ε` is the negative of the `ε` here.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularForm UpperHalfPlane

namespace CuspForm

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

/-- **Fricke eigenvalue of a newform.** Let `N ≥ 1` and let `f ∈ S₂(Γ₀(N))` be a normalized
newform of level `N` (`CuspForm.IsGamma0Newform`): `f` lies in the new subspace `S₂^new(N)`
(`CuspForm.newSubmoduleGamma0`), the orthogonal complement of the oldforms for the Petersson
product, `a₁(f) = 1`, and `f` is an eigenvector of the Hecke operators `T_ℓ` for the primes
`ℓ ∤ N`. Then the Fricke involution `W_N` (`CuspForm.fricke`) preserves `S₂^new(N)`, and
`f ∣₂ W_N = ε f` for some `ε ∈ {1, -1}`. Equivalently, `N⁻¹ z⁻² f(-1/(Nz)) = ε f(z)` for every
`z` in the upper half-plane, where `W_N • z = -1/(Nz)` (`UpperHalfPlane.coe_frickeGL_smul`).

Source: H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference
Series in Mathematics 101, AMS, 2004, author's version, (2.12) and (2.13), pp. 17–18, for the
involution `w_N` of `S₂^new(N)` and "for any newform `f` of level `N`, `w_N(f) = εf`, where
`ε = ±1`", a newform there being a normalised simultaneous eigenvector of the full Hecke algebra
in `S₂^new(N)` (p. 17); (2.12) prints `w_N(f) = (-1/(Nτ²)) f(-1/(Nτ²))`, which with the argument
`-1/(Nτ)` is `-(f ∣₂ W_N)`, so Darmon's `ε` is the negative of the `ε` here.

Source: C. Delaunay,
*Critical and ramification points of the modular parametrization of an elliptic curve*,
J. Théor. Nombres Bordeaux 17 (2005), 109–124, §2, p. 112, for `f ∣ W_Q = ±f`, whose case
`Q = N` is `f ∣₂ W_N = ±f`, there for the newform `f` attached to an elliptic curve over `ℚ` of
conductor `N` (p. 110).

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP,
1997, online edition, §2.4, p. 18, for the weight-two slash
`(f ∣ M)(z) = (ad - bc) (cz + d)⁻² f((az + b)/(cz + d))`, which gives the pointwise form. The
statement for a form asked to be an eigenvector of the `T_ℓ`, `ℓ ∤ N`, only is derived here.
No source cited here states this step. -/
theorem IsGamma0Newform.fricke_eigenvalue (hf : IsGamma0Newform f) :
    (∀ g ∈ newSubmoduleGamma0 N 2, fricke N 2 g ∈ newSubmoduleGamma0 N 2) ∧
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ fricke N 2 f = ε • f ∧
      ∀ z : ℍ, (N : ℂ)⁻¹ * (z : ℂ) ^ (-2 : ℤ) * f (frickeGL N • z) = ε * f z := by
  refine ⟨fun g hg => fricke_mem_newSubmoduleGamma0 hg, ?_⟩
  obtain ⟨δ, hδ, h⟩ := hf.exists_fricke_eq_neg_smul
  refine ⟨-δ, ?_, h, fun z => ?_⟩
  · rcases hδ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  · rw [← fricke_apply_two, h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

end CuspForm

end
