/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyComp

/-!
# Degrees of isogenies multiply under composition

Let `φ : W₁ → W₂` and `ψ : W₂ → W₃` be isogenies of elliptic curves over a field `F`, with the
degree `WeierstrassCurve.Isogeny.degree` (the dimension of `F(W₁)` over the image of `φ^*`, and `0`
for the zero isogeny). This file proves `deg (ψ ∘ φ) = deg ψ · deg φ`
(`WeierstrassCurve.Isogeny.degree_comp`), with no finiteness hypothesis.

## Main results

* `WeierstrassCurve.Isogeny.pullback_comp`: `(ψ ∘ φ)^* = φ^* ∘ ψ^*` for nonzero `φ` and `ψ`.
* `WeierstrassCurve.Isogeny.comp_ne_zero`: the composite of nonzero isogenies is nonzero.
* `WeierstrassCurve.Isogeny.degree_comp`, from the tower law along the embeddings
  `F(W₃) → F(W₂) → F(W₁)`, as products of `Module.finrank` (which is `0` on an infinite
  extension); Mathlib's `IntermediateField.relfinrank_mul_finrank_top` is the same law for
  intermediate fields of one extension.

## References

* Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, Lecture 5,
  Corollary 5.10 (cited as stated).
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0, Chapter 9, Section 9.6,
  the paragraph after Lemma 9.6.6 (cited as stated).
-/

@[expose] public section

open Polynomial

section Tower

variable {F K L E : Type*} [Field F] [Field K] [Field L] [Field E] [Algebra F K] [Algebra F L]
  [Algebra F E]

/-- For an embedding of fields `f : K → E` over `F`, the dimension of `E` over the image `f(K)` is
the dimension of `E` as a `K`-algebra through `f`. -/
private theorem finrank_fieldRange_eq_finrank_toAlgebra (f : K →ₐ[F] E) :
    Module.finrank f.fieldRange E =
      @Module.finrank K E _ _ (f.toRingHom.toAlgebra.toModule) := by
  let _ : Algebra K E := f.toRingHom.toAlgebra
  have hinj : Function.Injective f := f.toRingHom.injective
  let i : K ≃+* f.fieldRange :=
    RingEquiv.ofBijective (f.toRingHom.codRestrict f.fieldRange.toSubfield fun x => ⟨x, rfl⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨y, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun _ => rfl)).symm

/-- **The tower law along embeddings of fields.** For embeddings of fields `f : K → L` and
`g : L → E` over a field `F`, `[E : (g ∘ f)(K)] = [L : f(K)] · [E : g(L)]`, where `[E : M]` is
`Module.finrank` (and is `0` when the extension is infinite). -/
private theorem finrank_fieldRange_comp (f : K →ₐ[F] L) (g : L →ₐ[F] E) :
    Module.finrank (g.comp f).fieldRange E =
      Module.finrank f.fieldRange L * Module.finrank g.fieldRange E := by
  rw [finrank_fieldRange_eq_finrank_toAlgebra,
    finrank_fieldRange_eq_finrank_toAlgebra, finrank_fieldRange_eq_finrank_toAlgebra]
  let _ : Algebra K L := f.toRingHom.toAlgebra
  let _ : Algebra L E := g.toRingHom.toAlgebra
  let _ : Algebra K E := (g.comp f).toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank K L E).symm

end Tower

namespace WeierstrassCurve

variable {F : Type*} [Field F]

-- Use the decidable equality on function fields that `MulGood` and `genericPoint` are stated
-- with, rather than the one `FractionRing.instDecidableEq` derives from `DecidableEq F`.
attribute [local instance high] Affine.instDecidableEqFunctionField

namespace Isogeny

variable {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- Two `F`-algebra maps out of the function field `F(W)` agree when they agree on `x` and `y`. -/
private theorem functionField_algHom_ext' {W : WeierstrassCurve F} {L : Type*} [Field L]
    [Algebra F L] {f g : (Affine.baseChange W F).FunctionField →ₐ[F] L}
    (hx : f (Affine.genericX W F) = g (Affine.genericX W F))
    (hy : f (Affine.genericY W F) = g (Affine.genericY W F)) : f = g := by
  apply IsLocalization.algHom_ext (nonZeroDivisors (Affine.baseChange W F).CoordinateRing)
  exact Affine.CoordinateRing.algHom_ext' (f := f.comp (Algebra.algHom F _ _))
    (g := g.comp (Algebra.algHom F _ _)) hx hy

/-- **The composite of nonzero isogenies is nonzero.** -/
theorem comp_ne_zero {ψ : Isogeny W₂ W₃} {φ : Isogeny W₁ W₂} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    ψ.comp φ ≠ 0 := by
  intro h
  have h0 : Affine.Point.map (φ.pullback hφ) ψ.point = Affine.Point.map (φ.pullback hφ) 0 := by
    rw [Affine.Point.map_zero, ← comp_point ψ hφ, h, zero_point]
  exact point_ne_zero hψ (Affine.Point.map_injective _ h0)

/-- **Pullback of a composite.** For nonzero isogenies `φ : W₁ → W₂` and `ψ : W₂ → W₃`,
`(ψ ∘ φ)^* = φ^* ∘ ψ^*`. -/
theorem pullback_comp {ψ : Isogeny W₂ W₃} {φ : Isogeny W₁ W₂} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    (ψ.comp φ).pullback (comp_ne_zero hψ hφ) = (φ.pullback hφ).comp (ψ.pullback hψ) := by
  apply functionField_algHom_ext'
  · rw [pullback_genericX, AlgHom.comp_apply, pullback_genericX, comp_point ψ hφ,
      Affine.Point.xc_map]
  · rw [pullback_genericY, AlgHom.comp_apply, pullback_genericY, comp_point ψ hφ,
      Affine.Point.yc_map]

/-- **Degrees of isogenies multiply under composition.** For isogenies `φ : W₁ → W₂` and
`ψ : W₂ → W₃` of elliptic curves over a field `F`, `deg (ψ ∘ φ) = deg ψ · deg φ`, where the degree
of a nonzero isogeny is the dimension of `F(W₁)` over the image of `φ^*` (`Module.finrank`, `0` on
an infinite extension) and the zero isogeny has degree `0`. For nonzero `φ` and `ψ` this is the
tower law for `F(W₁) ⊇ φ^* F(W₂) ⊇ φ^* ψ^* F(W₃)`; if either factor is zero, so is the composite. -/
theorem degree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).degree = ψ.degree * φ.degree := by
  by_cases hφ : φ = 0
  · rw [hφ, comp_zero, degree_zero, degree_zero, mul_zero]
  by_cases hψ : ψ = 0
  · rw [hψ, zero_comp, degree_zero, degree_zero, zero_mul]
  rw [degree_of_ne_zero (comp_ne_zero hψ hφ), degree_of_ne_zero hψ, degree_of_ne_zero hφ,
    pullback_comp hψ hφ, finrank_fieldRange_comp]

end Isogeny

end WeierstrassCurve
