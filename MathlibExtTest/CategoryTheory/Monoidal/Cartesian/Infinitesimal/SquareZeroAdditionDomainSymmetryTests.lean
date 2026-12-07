/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAdditionDomainSymmetry
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! The swap reverses distinct coordinates of a pair with nonzero mixed product. -/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (fst snd toUnit)
open scoped AddMonObj RingObj CommRingObj DualNumber

noncomputable section

namespace SquareZeroAdditionDomainSymmetryTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber (DualNumber (ZMod 4))
private abbrev D := firstOrderInfinitesimals R
private abbrev P := additionDomain R
private abbrev π : P ⟶ D ⊗ D := pullback.fst _ (0 : 𝟙_ Type ⟶ R)
private def a : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr 2)
private def b : R := TrivSqZeroExt.inr 1

private lemma ha : a * a = 0 := by
  let c : DualNumber (ZMod 4) := TrivSqZeroExt.inr 2
  calc
    a * a = (TrivSqZeroExt.inl (c * c) : R) :=
      TrivSqZeroExt.inl_mul_inl (DualNumber (ZMod 4)) c c
    _ = 0 := by
      have h : c * c = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
      rw [h, TrivSqZeroExt.inl_zero]
private lemma hb : b * b = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private def point (r : R) (hr : r * r = 0) : Bool ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ r) (ConcreteCategory.hom_ext _ _ fun _ ↦ hr)

private theorem point_coord (r : R) (hr : r * r = 0) : point r hr ≫ ι R = ↾fun _ ↦ r := by
  unfold point
  rw [lift_ι]

private abbrev da := point a ha
private abbrev db := point b hb
private abbrev pair := CartesianMonoidalCategory.lift da db

private theorem actualProduct : pair ≫ multiply R ≫ ι R = ↾fun _ ↦ a * b := by
  rw [multiply_ι, MonObj.comp_mul]
  simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    point_coord]
  rfl

example : ((pair ≫ multiply R ≫ ι R) false).snd.snd = (2 : ZMod 4) ∧
    pair ≫ multiply R ≫ ι R ≠ 0 := by
  rw [actualProduct]
  refine ⟨rfl, ?_⟩
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0)
    (congrArg (fun f : Bool ⟶ R ↦ (f false).snd.snd) h)

private def admitted : Bool ⟶ P :=
  pullback.lift pair (toUnit Bool) (by
    rw [doubledProductCoord, AddMonObj.comp_add, actualProduct, AddMonObj.comp_zero]
    apply ConcreteCategory.hom_ext
    intro t
    change a * b + a * b = 0
    rfl)

private def coeffs (r : R) : ZMod 4 × ZMod 4 := (r.fst.snd, r.snd.fst)

private def ordered (p : Bool ⟶ D ⊗ D) : (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) :=
  (coeffs ((p ≫ fst D D ≫ ι R) false), coeffs ((p ≫ snd D D ≫ ι R) false))

example : ordered (admitted ≫ π) = ((2, 0), (0, 1)) := by
  have h : admitted ≫ π = pair := pullback.lift_fst _ _ _
  rw [h, ordered, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, point_coord, point_coord]
  rfl

-- Read the ordered coordinates via the native braiding and the actual pullback lift.
private theorem swapped_values : ordered (admitted ≫ π ≫ (β_ D D).hom) = ((0, 1), (2, 0)) := by
  have h : admitted ≫ π = pair := pullback.lift_fst _ _ _
  rw [← Category.assoc, h, ordered]
  simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst_assoc,
    CartesianMonoidalCategory.braiding_hom_snd_assoc, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, point_coord]
  rfl

example : ordered (admitted ≫ (additionDomainSwap R).hom ≫ π) = ((0, 1), (2, 0)) := by
  have h : (additionDomainSwap R).hom ≫ π = π ≫ (β_ D D).hom := by
    unfold additionDomainSwap
    rw [pullback.lift_fst]
  rw [h]
  exact swapped_values

example : ordered (admitted ≫ (additionDomainSwap R).inv ≫ π) = ((0, 1), (2, 0)) := by
  have h : (additionDomainSwap R).inv ≫ π = π ≫ (β_ D D).hom := by
    unfold additionDomainSwap
    rw [pullback.lift_fst]
  rw [h]
  exact swapped_values

-- The actual diagonal lift adds two copies of the outer coordinate, whose double is nonzero.
private theorem diagonal_value :
    ((db ≫ additionDomainDiagonal R ≫ additionDomainAdd R ≫ ι R) false).snd.fst =
      (2 : ZMod 4) := by
  have hp : additionDomainDiagonal R ≫ π =
      CartesianMonoidalCategory.lift (𝟙 D) (𝟙 D) := by
    unfold additionDomainDiagonal
    rw [pullback.lift_fst]
  have hs : additionDomainAdd R ≫ ι R = π ≫ carrierSum R := by
    unfold additionDomainAdd
    rw [lift_ι]
  rw [hs, ← Category.assoc (additionDomainDiagonal R), hp, carrierSum,
    AddMonObj.comp_add, AddMonObj.comp_add]
  simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp, point_coord]
  rfl

example : db ≫ additionDomainDiagonal R ≫ additionDomainAdd R ≫ ι R ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Bool ⟶ R ↦ (f false).snd.fst) h
  change ((db ≫ additionDomainDiagonal R ≫ additionDomainAdd R ≫ ι R) false).snd.fst = 0 at hv
  exact (by decide : (2 : ZMod 4) ≠ 0) (diagonal_value.symm.trans hv)

end SquareZeroAdditionDomainSymmetryTest
