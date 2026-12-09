/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.DualNumber

/-! Scaling the two axes of the iterated dual numbers by `-2` and `5` sends a nonzero
mixed coefficient to another nonzero coefficient under the original disk product. -/

noncomputable section

open CategoryTheory MonoidalCategory firstOrderInfinitesimals
open scoped CommRingObj RingObj

namespace SquareZeroProductSignedMapTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev S := DualNumber ℚ
private abbrev R := DualNumber S
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def scaleInner : S →ₐ[ℚ] S :=
  DualNumber.lift ⟨(Algebra.ofId ℚ S, TrivSqZeroExt.inr (-2 : ℚ)),
    TrivSqZeroExt.inr_mul_inr ℚ _ _, fun _ ↦ Commute.all _ _⟩

private def outerUnit : S := TrivSqZeroExt.inl (5 : ℚ)

private def scaleBoth : R →ₐ[ℚ] R :=
  DualNumber.lift (R := ℚ) (A := S) (B := R)
    ⟨((TrivSqZeroExt.inlAlgHom ℚ S S).comp scaleInner, TrivSqZeroExt.inr outerUnit),
      TrivSqZeroExt.inr_mul_inr S _ _, fun _ ↦ @Commute.all R _ _ _⟩

private theorem inner_formula (z : S) :
    scaleInner z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd * (-2 : ℚ)) := by
  rw [scaleInner, DualNumber.lift_apply_apply]
  change TrivSqZeroExt.inl z.fst +
    (TrivSqZeroExt.inl z.snd : S) * TrivSqZeroExt.inr (-2 : ℚ) = _
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul]

private theorem outer_formula (z : R) :
    scaleBoth z = TrivSqZeroExt.inl (scaleInner z.fst) +
      TrivSqZeroExt.inr (scaleInner z.snd * outerUnit) := by
  rw [scaleBoth, DualNumber.lift_apply_apply]
  change TrivSqZeroExt.inl (scaleInner z.fst) +
    (TrivSqZeroExt.inl (scaleInner z.snd) : R) * TrivSqZeroExt.inr outerUnit = _
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul]

private def scaleArrow : R ⟶ R := ↾fun z ↦ scaleBoth z

private instance : IsRingHom scaleArrow where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scaleBoth.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scaleBoth.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ scaleBoth.map_add p.1 p.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ scaleBoth.map_mul p.1 p.2)

private def x : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr (2 : ℚ) : S)
private def y : R := TrivSqZeroExt.inr (TrivSqZeroExt.inl (3 : ℚ) : S)
private theorem x_sq : x * x = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [x, smul_eq_mul, op_smul_eq_mul]
private theorem y_sq : y * y = 0 := TrivSqZeroExt.inr_mul_inr S _ _

private def diskLift (z : R) (hz : z * z = 0) : T ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ z) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hz))

private def diskPoint (z : R) (hz : z * z = 0) : D := diskLift z hz PUnit.unit

private theorem point_read (z : R) (hz : z * z = 0) : ι R (diskPoint z hz) = z :=
  congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private abbrev px := diskPoint x x_sq
private abbrev py := diskPoint y y_sq
private abbrev dmap : D ⟶ D := firstOrderInfinitesimals.map scaleArrow
private def cross (z : R) : ℚ := z.snd.snd

private theorem multiply_read (a b : D) : ι R (multiply R (a, b)) = ι R a * ι R b :=
  congrArg (fun f : D ⊗ D ⟶ R ↦ f (a, b)) (multiply_ι R)

private theorem map_read (a : D) : ι R (dmap a) = scaleBoth (ι R a) :=
  ConcreteCategory.congr_hom (map_ι scaleArrow) a

example : (ι R (dmap px)).fst.snd = -4 ∧ (ι R (dmap py)).snd.fst = 15 := by
  rw [map_read, map_read, point_read, point_read]
  repeat' apply And.intro
  all_goals
    norm_num [cross, outer_formula, inner_formula, x, y, outerUnit,
      smul_eq_mul, op_smul_eq_mul]

example : cross (ι R (multiply R (px, py))) = 6 := by
  rw [multiply_read, point_read, point_read]
  norm_num [cross, x, y, smul_eq_mul, op_smul_eq_mul]

example : cross (ι R ((multiply R ≫ dmap) (px, py))) = -60 := by
  change cross (ι R (dmap (multiply R (px, py)))) = _
  rw [map_read, multiply_read, point_read, point_read]
  norm_num [cross, outer_formula, inner_formula, x, y, outerUnit,
    smul_eq_mul, op_smul_eq_mul]

example : cross (ι R (((dmap ⊗ₘ dmap) ≫ multiply R) (px, py))) = -60 := by
  change cross (ι R (multiply R (dmap px, dmap py))) = _
  rw [multiply_read, map_read, map_read, point_read, point_read]
  norm_num [cross, outer_formula, inner_formula, x, y, outerUnit,
    smul_eq_mul, op_smul_eq_mul]

example : cross (ι R (multiply R (px, dmap py))) = 30 ∧
    cross (ι R (multiply R (dmap px, py))) = -12 ∧
    cross (ι R (multiply R (dmap px, diskPoint 0 (zero_mul 0)))) = 0 := by
  simp only [multiply_read, map_read, point_read]
  repeat' apply And.intro
  all_goals
    norm_num [cross, outer_formula, inner_formula, x, y, outerUnit,
      smul_eq_mul, op_smul_eq_mul]

end SquareZeroProductSignedMapTest
