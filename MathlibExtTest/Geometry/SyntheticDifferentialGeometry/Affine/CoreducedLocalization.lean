/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedLocalization
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FiniteRealProductShape

/-! Localizing a split real algebra at `(2,0)` inverts a nonunit. At the dual-number stage
the inverse of the actual shape unit takes the independently defined reduced point to a point
that reads `1/2` on the inverse of `(2,0)`. -/

noncomputable section

open CategoryTheory CommAlgCat Opposite SyntheticDifferentialGeometry.Affine

namespace CoreducedLocalizationTest

private abbrev Base := Fin 2 → ℝ
private def denom : Base := fun i ↦ if i = 0 then 2 else 0
private abbrev M : Submonoid Base := Submonoid.powers denom
private abbrev Loc := Localization M
private abbrev Test := of ℝ (DualNumber ℝ)
private abbrev RedTest := (reductionFunctor ℝ).obj Test
private abbrev Stage : Locusᵒᵖ := op (op Test)

private theorem baseCoreduced : IsIso (shapeUnit.app (uliftYoneda.{0}.obj (op (of ℝ Base)))) := by
  unfold uliftYoneda
  simp only [Functor.comp_obj]
  rw [← finiteRealProductShapeUnitIso_hom.{0} (Fin 2)]
  exact (finiteRealProductShapeUnitIso.{0} (Fin 2)).isIso_hom

attribute [local instance] baseCoreduced

private def evalZero : Base →ₐ[ℝ] ℝ := Pi.evalAlgHom ℝ _ 0

private theorem evalZero_denom : evalZero denom = 2 := by simp [evalZero, denom]

example : ¬ IsUnit denom := by
  intro h
  have hu := h.map (Pi.evalAlgHom ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  change IsUnit (denom 1) at hu
  have hval : denom 1 = 0 := by simp [denom]
  rw [hval] at hu
  exact not_isUnit_zero hu

example : ¬ IsReduced Test := by
  intro h
  have he := @IsReduced.eq_zero _ _ _ h (DualNumber.eps : DualNumber ℝ)
    ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd he)

private theorem denom_units {P : Type} [CommRing P] [Algebra ℝ P]
    (f : Base →ₐ[ℝ] P) (hf : IsUnit (f denom)) (m : M) : IsUnit (f m) := by
  obtain ⟨n, hn⟩ := m.property
  rw [← hn, map_pow]
  exact hf.pow _

private def dualBasePoint : Base →ₐ[ℝ] DualNumber ℝ := (Algebra.ofId ℝ _).comp evalZero

private def reducedBasePoint : Base →ₐ[ℝ] RedTest := (Algebra.ofId ℝ _).comp evalZero

private theorem real_two_unit : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero

private theorem dualBasePoint_denom_unit : IsUnit (dualBasePoint denom) := by
  change IsUnit (algebraMap ℝ (DualNumber ℝ) (evalZero denom))
  rw [evalZero_denom]
  exact real_two_unit.map (algebraMap ℝ (DualNumber ℝ))

private theorem reducedBasePoint_denom_unit : IsUnit (reducedBasePoint denom) := by
  change IsUnit (algebraMap ℝ RedTest (evalZero denom))
  rw [evalZero_denom]
  exact real_two_unit.map (algebraMap ℝ RedTest)

private def nativePoint : of ℝ Loc ⟶ Test :=
  ofHom (IsLocalization.liftAlgHom (denom_units dualBasePoint dualBasePoint_denom_unit))

private def reducedPoint : of ℝ Loc ⟶ RedTest :=
  ofHom (IsLocalization.liftAlgHom (denom_units reducedBasePoint reducedBasePoint_denom_unit))

private theorem nativePoint_reduction :
    nativePoint ≫ (reductionUnit ℝ).app Test = reducedPoint := by
  apply CommAlgCat.hom_ext
  apply IsLocalization.algHom_ext M
  apply AlgHom.ext
  intro x
  change (reductionUnit ℝ).app Test (nativePoint (algebraMap Base Loc x)) =
    reducedPoint (algebraMap Base Loc x)
  change (reductionUnit ℝ).app Test
      (IsLocalization.liftAlgHom (denom_units dualBasePoint dualBasePoint_denom_unit)
        (algebraMap Base Loc x)) =
    IsLocalization.liftAlgHom (denom_units reducedBasePoint reducedBasePoint_denom_unit)
      (algebraMap Base Loc x)
  simp only [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact ((reductionUnit ℝ).app Test).hom.commutes (evalZero x)

private abbrev e := localizationShapeUnitIso.{0} (L := Loc) M

private theorem nativeForward : e.hom.app Stage (ULift.up nativePoint.op) =
    ULift.up reducedPoint.op := by
  rw [localizationShapeUnitIso_hom]
  exact congrArg (fun f : of ℝ Loc ⟶ RedTest ↦ ULift.up f.op) nativePoint_reduction

private theorem actualInverse :
    (e.inv.app Stage (ULift.up reducedPoint.op)).down.unop = nativePoint := by
  have h := congrArg ((e.app Stage).inv) nativeForward
  let x : (uliftYoneda.{0}.obj (op (of ℝ Loc))).obj Stage := ULift.up nativePoint.op
  have hid := ConcreteCategory.congr_hom ((e.app Stage).hom_inv_id) x
  exact congrArg (fun y : (uliftYoneda.{0}.obj (op (of ℝ Loc))).obj Stage ↦ y.down.unop)
    (h.symm.trans hid)

private def inverseDenominator : Loc := IsLocalization.mk' Loc 1 ⟨denom, Submonoid.mem_powers _⟩

private theorem nativePoint_inverseDenominator :
    nativePoint inverseDenominator = algebraMap ℝ (DualNumber ℝ) ((2 : ℝ)⁻¹) := by
  apply (IsLocalization.lift_mk'_spec (denom_units dualBasePoint dualBasePoint_denom_unit)
    1 _ ⟨denom, Submonoid.mem_powers _⟩).2
  rw [map_one]
  change 1 = algebraMap ℝ (DualNumber ℝ) (evalZero denom) *
    algebraMap ℝ (DualNumber ℝ) ((2 : ℝ)⁻¹)
  rw [evalZero_denom, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

example : (e.inv.app Stage (ULift.up reducedPoint.op)).down.unop inverseDenominator =
    algebraMap ℝ (DualNumber ℝ) ((2 : ℝ)⁻¹) := by
  rw [actualInverse, nativePoint_inverseDenominator]

private abbrev baseIso := finiteRealProductShapeUnitIso.{0} (Fin 2)

private theorem reducedPoint_restrict :
    ofHom (IsScalarTower.toAlgHom ℝ Base Loc) ≫ reducedPoint = ofHom reducedBasePoint := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change IsLocalization.liftAlgHom (denom_units reducedBasePoint reducedBasePoint_denom_unit)
    (algebraMap Base Loc a) = reducedBasePoint a
  exact IsLocalization.lift_eq (denom_units reducedBasePoint reducedBasePoint_denom_unit) a

private theorem baseComponentInv :
    inv ((shapeUnit.app (uliftYoneda.{0}.obj (op (of ℝ Base)))).app Stage) =
      baseIso.inv.app Stage := by
  apply IsIso.inv_eq_of_hom_inv_id
  have h : baseIso.hom = shapeUnit.app (uliftYoneda.{0}.obj (op (of ℝ Base))) :=
    finiteRealProductShapeUnitIso_hom.{0} (Fin 2)
  rw [← h]
  exact baseIso.hom_inv_id_app Stage

private def baseInverse : of ℝ Base ⟶ Test :=
  (baseIso.inv.app Stage (ULift.up (ofHom reducedBasePoint).op)).down.unop

private theorem baseInverse_indicator : baseInverse (Pi.single (0 : Fin 2) 1) = 1 := by
  have h := finiteRealProductShapeUnitIso_inv_app.{0} (Fin 2) Test (ofHom reducedBasePoint)
  have hi : IsIdempotentElem (baseInverse (Pi.single (0 : Fin 2) 1)) := h.1.idem 0
  apply eq_of_isNilpotent_sub_of_isIdempotentElem hi (by simp [IsIdempotentElem])
  apply mem_nilradical.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let q := Ideal.Quotient.mkₐ ℝ (nilradical (DualNumber ℝ))
  change q ((baseInverse (Pi.single (0 : Fin 2) 1) : DualNumber ℝ) - 1) = 0
  have hr : q (baseInverse (Pi.single (0 : Fin 2) 1)) =
      algebraMap ℝ RedTest (evalZero (Pi.single (0 : Fin 2) 1)) := h.2.1 0
  rw [map_sub, hr, map_one]
  simp [evalZero]
  exact sub_self (1 : DualNumber ℝ ⧸ nilradical (DualNumber ℝ))

private theorem baseInverse_denom :
    baseInverse denom = algebraMap ℝ (DualNumber ℝ) (2 : ℝ) := by
  have hs : denom = algebraMap ℝ Base (2 : ℝ) * Pi.single (0 : Fin 2) 1 := by
    funext i
    by_cases h : i = 0
    · subst i
      simp [denom]
    · simp [denom, h]
  change baseInverse.hom denom = _
  rw [hs, map_mul, baseInverse.hom.commutes]
  change algebraMap ℝ (DualNumber ℝ) (2 : ℝ) * baseInverse (Pi.single (0 : Fin 2) 1) = _
  rw [baseInverse_indicator, mul_one]

private theorem baseInverse_units : ∀ s : M, IsUnit (baseInverse.hom s) :=
  denom_units baseInverse.hom (by
    change IsUnit (baseInverse denom)
    rw [baseInverse_denom]
    exact real_two_unit.map (algebraMap ℝ (DualNumber ℝ)))

private theorem actualInverse_lift :
    ((e.inv.app Stage (ULift.up reducedPoint.op)).down.unop).hom =
      IsLocalization.liftAlgHom baseInverse_units := by
  rw [localizationShapeUnitIso_inv_app]
  apply IsLocalization.algHom_ext M
  apply AlgHom.ext
  intro a
  change localizationPointLift M Test reducedPoint (algebraMap Base Loc a) =
    IsLocalization.liftAlgHom baseInverse_units (algebraMap Base Loc a)
  rw [localizationPointLift_algebraMap, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_eq, reducedPoint_restrict, baseComponentInv]
  rfl

example : (e.inv.app Stage (ULift.up reducedPoint.op)).down.unop inverseDenominator =
    algebraMap ℝ (DualNumber ℝ) ((2 : ℝ)⁻¹) := by
  change ((e.inv.app Stage (ULift.up reducedPoint.op)).down.unop).hom inverseDenominator = _
  rw [actualInverse_lift]
  apply (IsLocalization.lift_mk'_spec baseInverse_units 1 _ ⟨denom, Submonoid.mem_powers _⟩).2
  rw [map_one]
  change 1 = baseInverse denom * algebraMap ℝ (DualNumber ℝ) ((2 : ℝ)⁻¹)
  rw [baseInverse_denom, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

end CoreducedLocalizationTest
