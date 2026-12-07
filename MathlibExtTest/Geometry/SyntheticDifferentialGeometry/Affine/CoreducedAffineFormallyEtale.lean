/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedAffineFormallyEtale

/-!
# Consumer tests over a proper square-zero quotient

The quotient of two complex dual-number factors augments the first factor but retains
the second infinitesimal. A complex point, with identity and conjugation in its two
coordinates, lifts uniquely through this quotient.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev A := of ℝ ℂ
private abbrev D := DualNumber ℂ
private abbrev T := D × D
private abbrev Q := ℂ × D
private abbrev eps : D := DualNumber.eps
private abbrev Y := uliftYoneda.{0}.obj (op A)

local instance : Algebra.FinitePresentation ℝ ℂ :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

local instance : IsIso (shapeUnit.app Y) := by
  let := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  exact (finitelyPresentedEtaleShapeUnitIso.{0} A).isIso_hom

private def partialAugmentation : T →ₐ[ℝ] Q :=
  (TrivSqZeroExt.fstHom ℝ ℂ ℂ).prodMap (AlgHom.id ℝ D)

private abbrev I : Ideal T := RingHom.ker partialAugmentation.toRingHom

private theorem I_sq : I ^ 2 = ⊥ := by
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  change partialAugmentation x = 0 at hx
  change partialAugmentation y = 0 at hy
  have hx₁ : x.1.fst = 0 := congrArg Prod.fst hx
  have hy₁ : y.1.fst = 0 := congrArg Prod.fst hy
  have hx₂ : x.2 = 0 := congrArg Prod.snd hx
  change x * y = 0
  apply Prod.ext
  · apply TrivSqZeroExt.ext
    · change x.1.fst * y.1.fst = 0
      rw [hx₁, zero_mul]
    · change x.1.fst * y.1.snd + x.1.snd * y.1.fst = 0
      rw [hx₁, hy₁, zero_mul, mul_zero, zero_add]
  · change x.2 * y.2 = 0
    rw [hx₂, zero_mul]

private theorem I_nil : I ≤ nilradical T := by
  intro x hx
  apply mem_nilradical.mpr
  have h := Ideal.pow_mem_pow hx 2
  rw [I_sq] at h
  exact ⟨2, h⟩

example : I ≠ ⊥ := by
  intro h
  have he : ((eps, 0) : T) ∈ I := rfl
  rw [h] at he
  have hz : ((eps, 0) : T) = 0 := he
  exact one_ne_zero (congrArg (fun x : T ↦ x.1.snd) hz)

example : I < nilradical T := lt_of_le_of_ne I_nil fun h ↦ by
  have hn : IsNilpotent ((0, eps) : T) := ⟨2,
    Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩
  have he : ((0, eps) : T) ∈ I := h.symm ▸ mem_nilradical.mpr hn
  change partialAugmentation (0, eps) = 0 at he
  exact one_ne_zero (congrArg (fun x : Q ↦ x.2.snd) he)

private def quotientIdentification : (T ⧸ I) ≃ₐ[ℝ] Q :=
  Ideal.quotientKerAlgEquivOfSurjective (f := partialAugmentation)
    (fun x ↦ ⟨(TrivSqZeroExt.inl x.1, x.2), rfl⟩)

private def complexInclusion : ℂ →ₐ[ℝ] D := TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ

private def targetPoint : ℂ →ₐ[ℝ] T ⧸ I := quotientIdentification.symm.toAlgHom.comp
  ((AlgHom.id ℝ ℂ).prod (complexInclusion.comp Complex.conjAe.toAlgHom))

private def explicitLift : ℂ →ₐ[ℝ] T :=
  complexInclusion.prod (complexInclusion.comp Complex.conjAe.toAlgHom)

private theorem explicitLift_quotient :
    (Ideal.Quotient.mkₐ ℝ I).comp explicitLift = targetPoint := by
  apply AlgHom.ext
  intro z
  apply quotientIdentification.injective
  change quotientIdentification (Ideal.Quotient.mk I (explicitLift z)) =
    quotientIdentification (quotientIdentification.symm (z, complexInclusion (Complex.conjAe z)))
  rw [AlgEquiv.apply_symm_apply]
  rfl

private def nativeLift : ℂ →ₐ[ℝ] T := by
  letI : Algebra.FormallyEtale ℝ ℂ := formallyEtale_of_isIso_shapeUnit_yoneda.{0} A
  exact Algebra.FormallySmooth.lift I ⟨2, I_sq⟩ targetPoint

example : (nativeLift Complex.I).1.fst = Complex.I ∧
    (nativeLift Complex.I).2.fst = -Complex.I := by
  let : Algebra.FormallyEtale ℝ ℂ := formallyEtale_of_isIso_shapeUnit_yoneda.{0} A
  have h := bijective_nilQuotient_comp_of_isIso_shapeUnit.{0} A I I_nil
  have hlift : nativeLift = explicitLift := h.1
    ((Algebra.FormallySmooth.comp_lift I ⟨2, I_sq⟩ targetPoint).trans explicitLift_quotient.symm)
  rw [hlift]
  exact ⟨rfl, Complex.conj_I⟩

example : Complex.I ≠ 0 ∧ -Complex.I ≠ 0 :=
  ⟨Complex.I_ne_zero, neg_ne_zero.mpr Complex.I_ne_zero⟩
