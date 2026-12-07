/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIdealAnnihilatorAction
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAnnihilatorTranslation
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber

/-!
Two independent offsets in the outer dual ideal act at each stage. The inner
dual generator is a disk point but fails the common annihilator condition.
-/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj CommRingObj RingObj DualNumber

noncomputable section

namespace SquareZeroIdealAnnihilatorActionTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Inner := DualNumber ℤ
private abbrev R := DualNumber Inner
private abbrev D := firstOrderInfinitesimals R

private def outer (n : ℤ) : R := TrivSqZeroExt.inr (n : Inner)

private def projection : (Bool ⟶ R) →+* (Bool → Inner) where
  toFun f b := (f b).fst
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private abbrev I : Ideal (Bool ⟶ R) := RingHom.ker projection

private theorem mem_outer {f : Bool ⟶ R} (hf : f ∈ I) (b : Bool) :
    f b = TrivSqZeroExt.inr (f b).snd := by
  apply (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner Inner (f b)).mp
  change (f b).fst = 0
  exact congrFun (RingHom.mem_ker.mp hf) b

private theorem squareZero : I * I = ⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro f hf g hg
  apply Ideal.mem_bot.mpr
  apply ConcreteCategory.hom_ext
  intro b
  change f b * g b = 0
  rw [mem_outer hf b, mem_outer hg b, TrivSqZeroExt.inr_mul_inr]

private def offset (n : Bool → ℤ) : I := ⟨↾fun b ↦ outer (n b), RingHom.mem_ker.mpr rfl⟩

private def start : I := offset fun b ↦ if b then 7 else 3
private def a : I := offset fun b ↦ if b then 4 else 1
private def b : I := offset fun b ↦ if b then -1 else 2

private def readAt (p : Bool) (f : Bool ⟶ R) : ℤ := (f p).snd.fst

example : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg (fun t : I ↦ readAt false t.val) h
    change (1 : ℤ) = 0 at hv
    exact one_ne_zero hv
  · intro h
    have hv := congrArg (fun t : I ↦ readAt true t.val) h
    change (-1 : ℤ) = 0 at hv
    omega

private def x : idealAnnihilatorFibre R I squareZero :=
  ⟨idealDiskPoint R I squareZero start, (idealAnnihilator_condition R I squareZero _).2
    fun t ↦ by
      rw [idealDiskPoint_coord]
      exact Ideal.mem_bot.mp (squareZero ▸ Ideal.mul_mem_mul start.property t.property)⟩

local instance : AddAction I (idealAnnihilatorFibre R I squareZero) :=
  idealAnnihilatorAddAction R I squareZero

private theorem direct_coord (t : I) (y : idealAnnihilatorFibre R I squareZero) :
    (t +ᵥ y).val ≫ ι R = y.val ≫ ι R + (t : Bool ⟶ R) := by
  change (idealAnnihilatorTranslate R I squareZero t y).val ≫ ι R = _
  simp only [idealAnnihilatorTranslate, translateInFixedFibre, annihilatorTranslate,
    firstOrderInfinitesimals.shift, idealDiskPoint, firstOrderInfinitesimals.lift_ι]
  exact firstOrderInfinitesimals.lift_ι _ (square_add R (comp_ι_mul_comp_ι R y.val)
    (ideal_mul_eq_zero R squareZero t t) ((idealAnnihilator_condition R I squareZero y.val).1
      y.property t))

/-- The sum and the two successive translations give the same coordinates by direct evaluation. -/
example : readAt false (((a + b) +ᵥ x).val ≫ ι R) = 6 ∧
    readAt true (((a + b) +ᵥ x).val ≫ ι R) = 10 ∧
    readAt false ((a +ᵥ (b +ᵥ x)).val ≫ ι R) = 6 ∧
    readAt true ((a +ᵥ (b +ᵥ x)).val ≫ ι R) = 10 := by
  simp only [direct_coord, x, idealDiskPoint_coord]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def flip : Bool ⟶ Bool := ↾Bool.not

private theorem flip_maps : I.map (idealStageRestriction R flip) ≤ I := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  apply RingHom.mem_ker.mpr
  funext p
  exact congrFun (RingHom.mem_ker.mp hf) (!p)

private theorem flip_covers : I ≤ I.map (idealStageRestriction R flip) := by
  intro f hf
  have hflip := flip_maps (Ideal.mem_map_of_mem (idealStageRestriction R flip) hf)
  have hff : idealStageRestriction R flip (idealStageRestriction R flip f) = f := by
    apply ConcreteCategory.hom_ext
    intro p
    change f (!(!p)) = f p
    rw [Bool.not_not]
  exact hff ▸ Ideal.mem_map_of_mem (idealStageRestriction R flip) hflip

private abbrev restrict := restrictIdealAnnihilator R flip squareZero squareZero flip_covers
private abbrev flipOffset := restrictIdealOffset R flip flip_maps

/-- Restriction interchanges the two coordinates on each of the actual translation paths. -/
example : readAt false ((restrict (a +ᵥ x)).val ≫ ι R) = 11 ∧
    readAt true ((restrict (a +ᵥ x)).val ≫ ι R) = 4 ∧
    readAt false (((flipOffset a) +ᵥ restrict x).val ≫ ι R) = 11 ∧
    readAt true (((flipOffset a) +ᵥ restrict x).val ≫ ι R) = 4 := by
  constructor
  · change readAt true ((a +ᵥ x).val ≫ ι R) = 11
    rw [direct_coord]
    simp only [x, idealDiskPoint_coord]
    rfl
  constructor
  · change readAt false ((a +ᵥ x).val ≫ ι R) = 4
    rw [direct_coord]
    simp only [x, idealDiskPoint_coord]
    rfl
  · rw [direct_coord]
    have hx : (restrict x).val ≫ ι R = flip ≫ (start : Bool ⟶ R) := by
      change (flip ≫ idealDiskPoint R I squareZero start) ≫ ι R = _
      rw [Category.assoc, idealDiskPoint_coord]
    rw [hx]
    exact ⟨rfl, rfl⟩

private def inner : Inner := TrivSqZeroExt.inr 1
private def other : R := TrivSqZeroExt.inl inner
private theorem other_sq : other * other = 0 := by
  rw [other, TrivSqZeroExt.inl_mul_inl, inner, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private def outside : Bool ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ other) (ConcreteCategory.hom_ext _ _ fun _ ↦ other_sq)

/-- Multiplication by the offset has a nonzero mixed coefficient on the other nilpotent axis. -/
private theorem outside_mixed :
    (((CartesianMonoidalCategory.lift outside (idealDiskPoint R I squareZero a) ≫
      multiply R) ≫ ι R) false).snd.snd = (1 : ℤ) := by
  have hp : (CartesianMonoidalCategory.lift outside (idealDiskPoint R I squareZero a) ≫
      multiply R) ≫ ι R = (outside ≫ ι R) * (a : Bool ⟶ R) := by
    rw [Category.assoc, multiply_ι, MonObj.comp_mul]
    simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      idealDiskPoint_coord]
  have hcoord : outside ≫ ι R = ↾fun _ ↦ other := firstOrderInfinitesimals.lift_ι _ _
  rw [hp, hcoord]
  rfl

example : ¬ ∀ t : I, CartesianMonoidalCategory.lift outside (idealDiskPoint R I squareZero t) ≫
    multiply R = CartesianMonoidalCategory.toUnit Bool ≫ zero R := by
  intro h
  have hn := congrArg (fun f : Bool ⟶ D ↦ ((f ≫ ι R) false).snd.snd) (h a)
  change _ = (((CartesianMonoidalCategory.toUnit Bool ≫ zero R) ≫ ι R) false).snd.snd at hn
  rw [outside_mixed, toUnit_zero_ι] at hn
  exact one_ne_zero hn

#print axioms idealAnnihilatorAddAction
#print axioms restrict_idealAnnihilatorTranslate

end SquareZeroIdealAnnihilatorActionTests
