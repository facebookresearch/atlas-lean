/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductScalarAction
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber

/-!
The tensor identities use the native scalar action and canonical product. In iterated dual
numbers over `ZMod 3`, the product of the two generators has mixed coefficient `1`, whereas
scaling either input by `2` gives mixed coefficient `2`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (lift lift_fst_assoc lift_snd_assoc)
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroProductScalarActionTest

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R
local notation "σ" => ModObj.smul (M := R) (X := D)

example : σ ▷ D ≫ multiply R = (α_ R D D).hom ≫ (R ◁ multiply R) ≫ σ :=
  multiply_after_smul_first R

example : D ◁ σ ≫ multiply R =
    (α_ D R D).inv ≫ (β_ D R).hom ▷ D ≫ (α_ R D D).hom ≫ (R ◁ multiply R) ≫ σ :=
  multiply_after_smul_second R

example {S : C} (r : S ⟶ R) (x y : S ⟶ D) :
    lift x (r • y) ≫ multiply R ≫ ι R = r * ((x ≫ ι R) * (y ≫ ι R)) := by
  rw [← Category.assoc, multiply_smul_second_points, smul_multiply_points_ι]

end Abstract

section Concrete

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Inner := DualNumber (ZMod 3)
private abbrev R := DualNumber Inner
private abbrev D := firstOrderInfinitesimals R

private def innerEpsilon : Inner := TrivSqZeroExt.inr 1
private def epsilon : R := TrivSqZeroExt.inl innerEpsilon
private def eta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  have h : innerEpsilon * innerEpsilon = 0 := TrivSqZeroExt.inr_mul_inr (ZMod 3) _ _
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (innerEpsilon * innerEpsilon) : R) :=
      TrivSqZeroExt.inl_mul_inl Inner innerEpsilon innerEpsilon
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private def diskPoint (x : R) (hx : x * x = 0) : 𝟙_ Type ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))

private theorem diskPoint_coord (x : R) (hx : x * x = 0) :
    (diskPoint x hx ≫ ι R) PUnit.unit = x :=
  congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private def sampleX := diskPoint epsilon epsilon_sq
private def sampleY := diskPoint eta eta_sq
private def scalar : 𝟙_ Type ⟶ R := ↾fun _ ↦ 2

example : scalar PUnit.unit ≠ 1 := by
  intro h
  have h' : (2 : ZMod 3) = 1 :=
    congrArg (fun z : R ↦ TrivSqZeroExt.fst (TrivSqZeroExt.fst z)) h
  exact (by decide : (2 : ZMod 3) ≠ 1) h'

private def cross (z : R) : ZMod 3 := TrivSqZeroExt.snd (TrivSqZeroExt.snd z)

private def unscaled : 𝟙_ Type ⟶ D := lift sampleX sampleY ≫ multiply R
private def scaled : 𝟙_ Type ⟶ D := scalar • unscaled
private def scaledFirst : 𝟙_ Type ⟶ D := lift (scalar • sampleX) sampleY ≫ multiply R
private def scaledSecond : 𝟙_ Type ⟶ D := lift sampleX (scalar • sampleY) ≫ multiply R

private theorem unscaled_coord : (unscaled ≫ ι R) PUnit.unit = epsilon * eta := by
  have h : unscaled ≫ ι R = (sampleX ≫ ι R) * (sampleY ≫ ι R) := by
    rw [unscaled, Category.assoc, multiply_ι, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]
  have he := congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) h
  change (unscaled ≫ ι R) PUnit.unit =
    (sampleX ≫ ι R) PUnit.unit * (sampleY ≫ ι R) PUnit.unit at he
  exact he.trans
    (congrArg₂ (· * ·) (diskPoint_coord epsilon epsilon_sq) (diskPoint_coord eta eta_sq))

private theorem scaled_coord : (scaled ≫ ι R) PUnit.unit = 2 * (epsilon * eta) := by
  have he := congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit)
    (smul_multiply_points_ι R scalar sampleX sampleY)
  change (scaled ≫ ι R) PUnit.unit =
    2 * ((sampleX ≫ ι R) PUnit.unit * (sampleY ≫ ι R) PUnit.unit) at he
  exact he.trans (congrArg (fun z : R ↦ 2 * z)
    (congrArg₂ (· * ·) (diskPoint_coord epsilon epsilon_sq) (diskPoint_coord eta eta_sq)))

private theorem unscaled_cross : cross ((unscaled ≫ ι R) PUnit.unit) = 1 := by
  rw [unscaled_coord]
  simp [cross, epsilon, eta, innerEpsilon, smul_eq_mul]

private theorem scaled_cross : cross ((scaled ≫ ι R) PUnit.unit) = 2 := by
  rw [scaled_coord, epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  change cross (TrivSqZeroExt.inl (TrivSqZeroExt.inl (2 : ZMod 3)) *
    TrivSqZeroExt.inr innerEpsilon) = 2
  simp [cross, innerEpsilon, smul_eq_mul]

example : cross ((scaledFirst ≫ ι R) PUnit.unit) = 2 := by
  have h : scaledFirst = scaled := multiply_smul_first_points R scalar sampleX sampleY
  exact (congrArg (fun f : 𝟙_ Type ⟶ D ↦ cross ((f ≫ ι R) PUnit.unit)) h).trans scaled_cross

example : cross ((scaledSecond ≫ ι R) PUnit.unit) = 2 := by
  have h : scaledSecond = scaled := multiply_smul_second_points R scalar sampleX sampleY
  exact (congrArg (fun f : 𝟙_ Type ⟶ D ↦ cross ((f ≫ ι R) PUnit.unit)) h).trans scaled_cross

example : (unscaled ≫ ι R) PUnit.unit ≠ 0 := by
  intro h
  have hc := congrArg cross h
  rw [unscaled_cross] at hc
  exact (by decide : (1 : ZMod 3) ≠ 0) hc

example : (scaled ≫ ι R) PUnit.unit ≠ 0 := by
  intro h
  have hc := congrArg cross h
  rw [scaled_cross] at hc
  exact (by decide : (2 : ZMod 3) ≠ 0) hc

example : (scaled ≫ ι R) PUnit.unit ≠ (unscaled ≫ ι R) PUnit.unit := by
  intro h
  have hc := congrArg cross h
  rw [scaled_cross, unscaled_cross] at hc
  exact (by decide : (2 : ZMod 3) ≠ 1) hc

end Concrete

end SquareZeroProductScalarActionTest
