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
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # Outer augmentation and multiplication of independent infinitesimals -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (fst snd)
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroProductNaturalityTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev S := DualNumber (ZMod 2)
private abbrev R := DualNumber S
private abbrev D := firstOrderInfinitesimals R
private abbrev E := firstOrderInfinitesimals S
private abbrev T := 𝟙_ Type

private abbrev augmentation := TrivSqZeroExt.fstHom S S S
private def augment : R ⟶ S := ↾fun x ↦ augmentation x

private instance : IsRingHom augment where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ augmentation.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ augmentation.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ augmentation.map_add p.1 p.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ augmentation.map_mul p.1 p.2)

private def inner : S := TrivSqZeroExt.inr 1
private def epsilon : R := TrivSqZeroExt.inl inner
private def eta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr (ZMod 2) _ _
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (inner * inner) : R) :=
      TrivSqZeroExt.inl_mul_inl S inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_ne_zero : epsilon * eta ≠ 0 := by
  rw [epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  have he := congrArg (fun y : R ↦ y.snd.snd) h
  simp [inner] at he

private def diskPoint (x : R) (hx : x * x = 0) : T ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))

private theorem diskPoint_coord (x : R) (hx : x * x = 0) : ι R (diskPoint x hx PUnit.unit) = x :=
  congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private def pair : D ⊗ D :=
  (diskPoint epsilon epsilon_sq PUnit.unit, diskPoint eta eta_sq PUnit.unit)
private abbrev dmap : D ⟶ E := firstOrderInfinitesimals.map augment

private theorem source_read : ι R (multiply R pair) = epsilon * eta := by
  have h := congrArg (fun f : D ⊗ D ⟶ R ↦ f pair) (multiply_ι R)
  exact h.trans
    (congrArg₂ (· * ·) (diskPoint_coord epsilon epsilon_sq) (diskPoint_coord eta eta_sq))

example : ι R (multiply R pair) ≠ 0 := fun h ↦ mixed_ne_zero (source_read.symm.trans h)

private theorem mapped_first : ι S (dmap pair.1) = inner := by
  have h := congrArg (fun f : D ⟶ S ↦ f pair.1) (map_ι augment)
  exact h.trans (congrArg augment (diskPoint_coord epsilon epsilon_sq))

private theorem mapped_second : ι S (dmap pair.2) = 0 := by
  have h := congrArg (fun f : D ⟶ S ↦ f pair.2) (map_ι augment)
  exact h.trans (congrArg augment (diskPoint_coord eta eta_sq))

private abbrev multiplyThenMap : D ⊗ D ⟶ E := multiply R ≫ dmap
private abbrev mapThenMultiply : D ⊗ D ⟶ E := (dmap ⊗ₘ dmap) ≫ multiply S

example : multiplyThenMap = mapThenMultiply := multiply_map augment

private theorem multiply_then_map_read : ι S (multiplyThenMap pair) = 0 := by
  have h := congrArg (fun f : D ⟶ S ↦ f (multiply R pair)) (map_ι augment)
  exact h.trans ((congrArg augment source_read).trans
    (augmentation.map_mul epsilon eta |>.trans (mul_zero inner)))

private theorem map_then_multiply_read : ι S (mapThenMultiply pair) = 0 := by
  have h := congrArg (fun f : E ⊗ E ⟶ S ↦ f ((dmap ⊗ₘ dmap) pair)) (multiply_ι S)
  exact h.trans ((congrArg₂ (· * ·) mapped_first mapped_second).trans (mul_zero inner))

example : ι S (multiplyThenMap pair) = 0 ∧ ι S (mapThenMultiply pair) = 0 :=
  ⟨multiply_then_map_read, map_then_multiply_read⟩

example : firstOrderInfinitesimals.zero R ≫ dmap = firstOrderInfinitesimals.zero S :=
  zero_map augment

end SquareZeroProductNaturalityTest
