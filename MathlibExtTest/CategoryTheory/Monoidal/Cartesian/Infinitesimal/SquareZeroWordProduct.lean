/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWordProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.RingTheory.DualNumber

/-!
# Three independent square-zero coordinates

In three successive dual-number extensions of `ℤ`, the product of the three independent
infinitesimals has coefficient `1` in the highest mixed term. Repeating a coordinate instead
makes the product zero. The word morphism and iterated disk multiplication are evaluated
separately on the same tuple.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroWordProductTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := DualNumber ℤ
private abbrev E := DualNumber B
private abbrev A := DualNumber E
private abbrev D := firstOrderInfinitesimals A

private def inner : B := TrivSqZeroExt.inr 1
private def first : E := TrivSqZeroExt.inl inner
private def second : E := TrivSqZeroExt.inr 1
private def x : A := TrivSqZeroExt.inl first
private def y : A := TrivSqZeroExt.inl second
private def z : A := TrivSqZeroExt.inr 1

private theorem first_sq : first * first = 0 := by
  rw [first, TrivSqZeroExt.inl_mul_inl, inner, TrivSqZeroExt.inr_mul_inr,
    TrivSqZeroExt.inl_zero]

private theorem second_sq : second * second = 0 := TrivSqZeroExt.inr_mul_inr B _ _
private theorem x_sq : x * x = 0 := by
  calc
    x * x = (TrivSqZeroExt.inl (first * first) : A) :=
      TrivSqZeroExt.inl_mul_inl E first first
    _ = 0 := by rw [first_sq, TrivSqZeroExt.inl_zero]
private theorem y_sq : y * y = 0 := by
  calc
    y * y = (TrivSqZeroExt.inl (second * second) : A) :=
      TrivSqZeroExt.inl_mul_inl E second second
    _ = 0 := by rw [second_sq, TrivSqZeroExt.inl_zero]
private theorem z_sq : z * z = 0 := TrivSqZeroExt.inr_mul_inr E _ _

private def marker (a : A) : ℤ := a.snd.snd.snd

private theorem mixed_marker : marker ((x * y) * z) = 1 := by
  have hxy : x * y = (TrivSqZeroExt.inl (first * second) : A) :=
    TrivSqZeroExt.inl_mul_inl E first second
  have hz : (TrivSqZeroExt.inl (first * second) : A) * z =
      TrivSqZeroExt.inr ((first * second) • (1 : E)) :=
    TrivSqZeroExt.inl_mul_inr (first * second) (1 : E)
  have hinner : first * second = (TrivSqZeroExt.inr (inner • (1 : B)) : E) :=
    TrivSqZeroExt.inl_mul_inr inner (1 : B)
  rw [hxy, hz, smul_eq_mul, mul_one, hinner, smul_eq_mul, mul_one]
  rfl

private theorem repeated_product : (x * y) * x = 0 := by
  calc
    (x * y) * x = (x * x) * y := by ac_rfl
    _ = 0 := by rw [x_sq, zero_mul]

private def pt (a : A) (ha : a * a = 0) : D :=
  firstOrderInfinitesimals.lift (T := 𝟙_ Type) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ ha)) PUnit.unit

private theorem pt_coord (a : A) (ha : a * a = 0) : ι A (pt a ha) = a :=
  congrArg (fun f : 𝟙_ Type ⟶ A ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private abbrev stage : Fan (fun _ : Fin 3 ↦ D) :=
  (Types.productLimitCone (fun _ : Fin 3 ↦ D)).cone

private def sample : stage.pt := ![pt x x_sq, pt y y_sq, pt z z_sq]

private theorem c₀ : ι A (sample 0) = x := pt_coord x x_sq
private theorem c₁ : ι A (sample 1) = y := pt_coord y y_sq
private theorem c₂ : ι A (sample 2) = z := pt_coord z z_sq

private theorem nativeRead (a b : D) : ι A (multiply A (a, b)) = ι A a * ι A b :=
  congrArg (fun f : D ⊗ D ⟶ A ↦ f (a, b)) (multiply_ι A)

private def nativeTriple (i j k : Fin 3) : D :=
  multiply A (multiply A (sample i, sample j), sample k)

private theorem nativeMixed : marker (ι A (nativeTriple 0 1 2)) = 1 := by
  rw [nativeTriple, nativeRead, nativeRead, c₀, c₁, c₂, mixed_marker]

private theorem nativeRepeated : ι A (nativeTriple 0 1 0) = 0 := by
  rw [nativeTriple, nativeRead, nativeRead, c₀, c₁, repeated_product]

private def selectedProduct (i j k : Fin 3) : D :=
  wordProduct A stage [i, j, k] (by simp) sample

private theorem selectedRead (i j k : Fin 3) :
    ι A (selectedProduct i j k) = ι A (sample i) * (ι A (sample j) * ι A (sample k)) := by
  change (wordProduct A stage [i, j, k] _ ≫ ι A) sample = _
  unfold wordProduct
  rw [lift_ι]
  change ι A (sample i) * (ι A (sample j) * (ι A (sample k) * 1)) = _
  rw [mul_one]

example : marker (ι A (selectedProduct 0 1 2)) = 1 ∧
    marker (ι A (nativeTriple 0 1 2)) = 1 := by
  refine ⟨?_, nativeMixed⟩
  rw [selectedRead, c₀, c₁, c₂, ← mul_assoc, mixed_marker]

example : ι A (selectedProduct 0 1 0) = 0 ∧ ι A (nativeTriple 0 1 0) = 0 := by
  refine ⟨?_, nativeRepeated⟩
  rw [selectedRead, c₀, c₁, ← mul_assoc, repeated_product]

private theorem mixed_ne_zero : (x * y) * z ≠ 0 := by
  intro h
  exact Int.one_ne_zero (mixed_marker.symm.trans (congrArg marker h))

example : sample 0 ≠ sample 1 ∧ sample 0 ≠ sample 2 ∧ sample 1 ≠ sample 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hxy := congrArg (fun d : D ↦ ι A d) h
    rw [c₀, c₁] at hxy
    exact mixed_ne_zero (by rw [← hxy, x_sq, zero_mul])
  · intro h
    have hxz := congrArg (fun d : D ↦ ι A d) h
    rw [c₀, c₂] at hxz
    exact mixed_ne_zero (by rw [← hxz, repeated_product])
  · intro h
    have hyz := congrArg (fun d : D ↦ ι A d) h
    rw [c₁, c₂] at hyz
    exact mixed_ne_zero (by rw [← hyz, mul_assoc, y_sq, mul_zero])

example : ι A (selectedProduct 0 1 2) ≠ 0 := by
  rw [selectedRead, c₀, c₁, c₂, ← mul_assoc]
  exact mixed_ne_zero

end SquareZeroWordProductTest
