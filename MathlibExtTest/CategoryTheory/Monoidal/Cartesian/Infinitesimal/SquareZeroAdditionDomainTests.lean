/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAdditionDomain
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! Doubling kills a nonzero mixed term over `ZMod 4`, but not over the integers. -/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj RingObj CommRingObj DualNumber

noncomputable section

namespace SquareZeroAdditionDomainTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def point {A : Type} [CommRing A] (f : Bool → A) (h : ∀ b, f b * f b = 0) :
    Bool ⟶ firstOrderInfinitesimals A :=
  firstOrderInfinitesimals.lift (↾f) (ConcreteCategory.hom_ext _ _ h)

private theorem point_coord {A : Type} [CommRing A] (f : Bool → A) (h : ∀ b, f b * f b = 0) :
    point f h ≫ ι A = ↾f := by
  unfold point
  rw [lift_ι]

private theorem pair_sum {A : Type} [CommRing A] (x y : Bool ⟶ firstOrderInfinitesimals A) :
    CartesianMonoidalCategory.lift x y ≫ carrierSum A = (x ≫ ι A) + (y ≫ ι A) := by
  rw [carrierSum, AddMonObj.comp_add]
  simp

private theorem pair_product {A : Type} [CommRing A] (x y : Bool ⟶ firstOrderInfinitesimals A) :
    CartesianMonoidalCategory.lift x y ≫ multiply A ≫ ι A = (x ≫ ι A) * (y ≫ ι A) := by
  rw [multiply_ι, MonObj.comp_mul]
  simp

private abbrev R := DualNumber (DualNumber (ZMod 4))
private abbrev D := firstOrderInfinitesimals R
private def xVal (b : Bool) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr (if b then 0 else 2))
private def yVal (b : Bool) : R := TrivSqZeroExt.inr (if b then 3 else 1)

private def x : Bool ⟶ D := point xVal (fun b ↦ by
  rw [xVal, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero])
private def y : Bool ⟶ D := point yVal (fun _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _)
private abbrev pair := CartesianMonoidalCategory.lift x y

private theorem rawSum : pair ≫ carrierSum R = ↾fun b ↦ xVal b + yVal b := by
  rw [pair_sum]
  have hx : x ≫ ι R = ↾xVal := point_coord _ _
  have hy : y ≫ ι R = ↾yVal := point_coord _ _
  rw [hx, hy]
  rfl

private theorem rawProduct : pair ≫ multiply R ≫ ι R = ↾fun b ↦ xVal b * yVal b := by
  rw [pair_product]
  have hx : x ≫ ι R = ↾xVal := point_coord _ _
  have hy : y ≫ ι R = ↾yVal := point_coord _ _
  rw [hx, hy]
  rfl

private theorem mixedCoefficient : ((pair ≫ multiply R ≫ ι R) false).snd.snd = (2 : ZMod 4) := by
  rw [rawProduct]
  rfl

example : pair ≫ multiply R ≫ ι R ≠ 0 := by
  intro h
  have hz := congrArg (fun f : Bool ⟶ R ↦ (f false).snd.snd) h
  change ((pair ≫ multiply R ≫ ι R) false).snd.snd = 0 at hz
  exact (by decide : (2 : ZMod 4) ≠ 0) (mixedCoefficient.symm.trans hz)

private theorem pair_double_zero : pair ≫ doubledProductCoord R = 0 := by
  rw [doubledProductCoord, AddMonObj.comp_add, rawProduct]
  apply ConcreteCategory.hom_ext
  intro b
  cases b <;> rfl

private def admitted : Bool ⟶ additionDomain R :=
  pullback.lift pair (toUnit Bool) (by rw [pair_double_zero, AddMonObj.comp_zero])

private theorem inducedSum : admitted ≫ additionDomainAdd R ≫ ι R =
    ↾fun b ↦ xVal b + yVal b := by
  rw [additionDomainAdd, lift_ι, ← Category.assoc]
  exact (pullback.lift_fst_assoc _ _ _ _).trans rawSum

private def sumRead (v : R) : ZMod 4 × ZMod 4 := (v.fst.snd, v.snd.fst)

example : sumRead ((pair ≫ carrierSum R) false) = (2, 1) ∧
    sumRead ((admitted ≫ additionDomainAdd R ≫ ι R) false) = (2, 1) := by
  rw [rawSum, inducedSum]
  exact ⟨rfl, rfl⟩

private def flip : Bool ⟶ Bool := ↾Bool.not

example : sumRead ((flip ≫ admitted ≫ additionDomainAdd R ≫ ι R) false) = (0, 3) := by
  rw [inducedSum]
  rfl

example : IsPullback
    (pullback.fst (doubledProductCoord R) (0 : 𝟙_ Type ⟶ R)) (additionDomainAdd R)
    (carrierSum R) (ι R) := additionDomain_isPullback R

private abbrev B := DualNumber (DualNumber ℤ)
private def inner : B := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
private def outer : B := TrivSqZeroExt.inr 1
private def xB : Bool ⟶ firstOrderInfinitesimals B := point (fun _ ↦ inner) (fun _ ↦ by
  rw [inner, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero])
private def yB : Bool ⟶ firstOrderInfinitesimals B :=
  point (fun _ ↦ outer) (fun _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _)
private abbrev pairB := CartesianMonoidalCategory.lift xB yB

private theorem intSum : pairB ≫ carrierSum B = ↾fun _ ↦ inner + outer := by
  rw [pair_sum, show xB ≫ ι B = ↾fun _ ↦ inner from point_coord _ _,
    show yB ≫ ι B = ↾fun _ ↦ outer from point_coord _ _]
  rfl

private theorem intProduct : pairB ≫ multiply B ≫ ι B = ↾fun _ ↦ inner * outer := by
  rw [pair_product, show xB ≫ ι B = ↾fun _ ↦ inner from point_coord _ _,
    show yB ≫ ι B = ↾fun _ ↦ outer from point_coord _ _]
  rfl

example : ((pairB ≫ multiply B ≫ ι B) false).snd.snd = 1 ∧
    ((pairB ≫ doubledProductCoord B) false).snd.snd = 2 := by
  rw [doubledProductCoord, AddMonObj.comp_add, intProduct]
  exact ⟨rfl, rfl⟩

example : ((pairB ≫ carrierSum B) false).fst.snd = 1 ∧
    ((pairB ≫ carrierSum B) false).snd.fst = 1 := by
  rw [intSum]
  exact ⟨rfl, rfl⟩

-- The native carrier sum fails the disk equation, independently of the domain criterion.
example : ¬ ∃ z : Bool ⟶ firstOrderInfinitesimals B, z ≫ ι B = pairB ≫ carrierSum B := by
  rintro ⟨z, hz⟩
  have hs := comp_ι_mul_comp_ι B z
  rw [hz, intSum] at hs
  have h := congrArg (fun f : Bool ⟶ B ↦ (f false).snd.snd) hs
  change (2 : ℤ) = 0 at h
  exact (by decide : (2 : ℤ) ≠ 0) h

end SquareZeroAdditionDomainTest
