/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductCoherence
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber

/-!
Three independent square-zero coordinates in the iterated dual numbers have a nonzero triple
product. Both ways of multiplying their chosen disk points recover that product.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (fst snd)
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroProductCoherenceTest

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

example {X : C} (readout : D ⟶ X) :
    multiply R ▷ D ≫ multiply R ≫ readout =
      (α_ D D D).hom ≫ D ◁ multiply R ≫ multiply R ≫ readout :=
  firstOrderInfinitesimals.multiply_assoc_assoc R readout

end Abstract

section Types

private abbrev Base := ZMod 2
private abbrev OneDisk := DualNumber Base
private abbrev TwoDisks := DualNumber OneDisk
private abbrev Ring := DualNumber TwoDisks

local instance : CommRing OneDisk := TrivSqZeroExt.commRing (R := Base) (M := Base)
local instance : CommRing TwoDisks := TrivSqZeroExt.commRing (R := OneDisk) (M := OneDisk)
local instance : CommRing Ring := TrivSqZeroExt.commRing (R := TwoDisks) (M := TwoDisks)
local instance : CommRingObj (C := Type) Ring := PointwiseRingTest.typeCommRingObj Ring

private abbrev Disk := firstOrderInfinitesimals (Ring : Type)

private def firstInOne : OneDisk := TrivSqZeroExt.inr 1
private def firstInTwo : TwoDisks := TrivSqZeroExt.inl firstInOne
private def secondInTwo : TwoDisks := TrivSqZeroExt.inr 1
private def first : Ring := TrivSqZeroExt.inl firstInTwo
private def second : Ring := TrivSqZeroExt.inl secondInTwo
private def third : Ring := TrivSqZeroExt.inr 1

private theorem inl_sq_zero {A : Type*} [CommRing A] (x : A) (h : x * x = 0) :
    (TrivSqZeroExt.inl x : DualNumber A) * TrivSqZeroExt.inl x = 0 := by
  calc
    _ = (TrivSqZeroExt.inl (x * x) : DualNumber A) := TrivSqZeroExt.inl_mul_inl A x x
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem first_sq : first * first = 0 :=
  inl_sq_zero firstInTwo (inl_sq_zero firstInOne (TrivSqZeroExt.inr_mul_inr _ _ _))

private theorem second_sq : second * second = 0 :=
  inl_sq_zero secondInTwo (TrivSqZeroExt.inr_mul_inr _ _ _)

private theorem third_sq : third * third = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem triple_ne_zero : (first * second) * third ≠ 0 := by
  rw [first, second, third, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
    smul_eq_mul, mul_one, firstInTwo, secondInTwo, TrivSqZeroExt.inl_mul_inr,
    smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun x : Ring ↦ x.snd.snd.snd) h
  simp [firstInOne] at h'

private theorem first_ne_second : first ≠ second := by
  intro h
  apply triple_ne_zero
  rw [h, second_sq, zero_mul]

private def diskPoint (x : Ring) (hx : x * x = 0) : 𝟙_ Type ⟶ Disk :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))

private theorem diskPoint_coord (x : Ring) (hx : x * x = 0) :
    ι Ring (diskPoint x hx PUnit.unit) = x :=
  congrArg (fun f : 𝟙_ Type ⟶ Ring ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private abbrev firstPoint : Disk := diskPoint first first_sq PUnit.unit
private abbrev secondPoint : Disk := diskPoint second second_sq PUnit.unit
private abbrev thirdPoint : Disk := diskPoint third third_sq PUnit.unit

private def triple : ((Disk : Type) ⊗ Disk) ⊗ Disk := ((firstPoint, secondPoint), thirdPoint)

private theorem pair_coord (pair : (Disk : Type) ⊗ Disk) :
    ι Ring (multiply Ring pair) = ι Ring pair.1 * ι Ring pair.2 :=
  congrArg (fun f : (Disk : Type) ⊗ Disk ⟶ Ring ↦ f pair) (multiply_ι Ring)

private theorem left_coord :
    (multiply Ring ▷ (Disk : Type) ≫ multiply Ring ≫ ι Ring) triple =
      (first * second) * third := by
  change ι Ring (multiply Ring (multiply Ring (firstPoint, secondPoint), thirdPoint)) = _
  rw [pair_coord, pair_coord, diskPoint_coord, diskPoint_coord, diskPoint_coord]

private theorem right_coord :
    ((α_ (Disk : Type) Disk Disk).hom ≫ (Disk : Type) ◁ multiply Ring ≫
      multiply Ring ≫ ι Ring) triple = first * (second * third) := by
  change ι Ring (multiply Ring (firstPoint, multiply Ring (secondPoint, thirdPoint))) = _
  rw [pair_coord, pair_coord, diskPoint_coord, diskPoint_coord, diskPoint_coord]

example : (multiply Ring ▷ (Disk : Type) ≫ multiply Ring ≫ ι Ring) triple ≠ 0 :=
  left_coord ▸ triple_ne_zero

example : ((α_ (Disk : Type) Disk Disk).hom ≫ (Disk : Type) ◁ multiply Ring ≫
    multiply Ring ≫ ι Ring) triple ≠ 0 := by
  rw [right_coord, ← mul_assoc]
  exact triple_ne_zero

example : (multiply Ring ▷ (Disk : Type) ≫ multiply Ring ≫ ι Ring) triple =
    ((α_ (Disk : Type) Disk Disk).hom ≫ (Disk : Type) ◁ multiply Ring ≫
      multiply Ring ≫ ι Ring) triple := by
  rw [firstOrderInfinitesimals.multiply_assoc_assoc]

private def pair : (Disk : Type) ⊗ Disk := (firstPoint, secondPoint)

/-- The first coordinate changes under the symmetry, even though the product does not. -/
example : ((β_ (Disk : Type) Disk).hom ≫ fst _ _ ≫ ι Ring) pair ≠ (fst _ _ ≫ ι Ring) pair := by
  rw [CartesianMonoidalCategory.braiding_hom_fst_assoc]
  change ι Ring secondPoint ≠ ι Ring firstPoint
  rw [diskPoint_coord, diskPoint_coord]
  exact first_ne_second.symm

example : ((β_ (Disk : Type) Disk).hom ≫ multiply Ring ≫ ι Ring) pair = first * second := by
  rw [braiding_hom_multiply_assoc]
  change ι Ring (multiply Ring pair) = _
  rw [pair_coord]
  exact congrArg₂ (· * ·) (diskPoint_coord first first_sq) (diskPoint_coord second second_sq)

example : ((β_ (Disk : Type) Disk).inv ≫ multiply Ring ≫ ι Ring) pair = first * second := by
  rw [braiding_inv_multiply_assoc]
  change ι Ring (multiply Ring pair) = _
  rw [pair_coord]
  exact congrArg₂ (· * ·) (diskPoint_coord first first_sq) (diskPoint_coord second second_sq)

end Types

end SquareZeroProductCoherenceTest
