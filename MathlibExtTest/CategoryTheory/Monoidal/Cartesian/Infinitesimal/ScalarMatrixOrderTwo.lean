/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Matrix.Basis

/-! In the ordinary ring of three-by-three integer matrices, the sum of two consecutive
matrix units gives a scalar point of order two but has no first-order lift. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace ScalarMatrixOrderTwoTests

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := Matrix (Fin 3) (Fin 3) ℤ
private abbrev T := 𝟙_ Type
private abbrev x : A := Matrix.single 0 1 1
private abbrev y : A := Matrix.single 1 2 1
private abbrev z : A := Matrix.single 0 2 1
private def t : A := x + y

private theorem xy : x * y = z := by
  rw [Matrix.single_mul_single_same, one_mul]

private theorem yx : y * x = 0 :=
  Matrix.single_mul_single_of_ne (1 : ℤ) 1 (2 : Fin 3) 0 (by decide) 1

private theorem tt : t * t = z := by
  have xx : x * x = 0 := Matrix.single_mul_single_of_ne (1 : ℤ) 0 (1 : Fin 3) 0 (by decide) 1
  have yy : y * y = 0 := Matrix.single_mul_single_of_ne (1 : ℤ) 1 (2 : Fin 3) 1 (by decide) 1
  simp only [t, add_mul, mul_add, xx, xy, yx, yy, zero_add, add_zero]

private theorem cube : t ^ (2 + 1 : ℕ) = 0 := by
  have zx : z * x = 0 := Matrix.single_mul_single_of_ne (1 : ℤ) 0 (2 : Fin 3) 0 (by decide) 1
  have zy : z * y = 0 := Matrix.single_mul_single_of_ne (1 : ℤ) 0 (2 : Fin 3) 1 (by decide) 1
  rw [show (2 + 1 : ℕ) = 3 from rfl, pow_succ, pow_two, tt, t, mul_add, zx, zy, add_zero]

private def constant (a : A) : T ⟶ A := ↾fun _ ↦ a

private theorem cubeMap : constant t ^ (2 + 1 : ℕ) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  change t ^ (2 + 1 : ℕ) = 0
  exact cube

private def point : T ⟶ higherInfinitesimals A 2 :=
  higherInfinitesimals.lift A 2 (constant t) cubeMap

private theorem coordinate : point ≫ higherInfinitesimals.ι A 2 = constant t :=
  higherInfinitesimals.lift_ι A 2 _ _

example : ((point ≫ higherInfinitesimals.ι A 2) PUnit.unit) 0 1 = 1 ∧
    ((point ≫ higherInfinitesimals.ι A 2) PUnit.unit) 1 2 = 1 := by
  rw [coordinate]
  exact ⟨rfl, rfl⟩

example : (((point ≫ higherInfinitesimals.ι A 2) ^ 2) PUnit.unit) 0 2 = 1 := by
  rw [coordinate]
  change (t * t) 0 2 = 1
  rw [tt]
  rfl

example : ((point ≫ higherInfinitesimals.ι A 2) ^ (2 + 1 : ℕ)) PUnit.unit = 0 := by
  rw [coordinate]
  exact cube

example : ((constant x * constant y) PUnit.unit) 0 2 = 1 ∧
    ((constant y * constant x) PUnit.unit) 0 2 = 0 := by
  change (x * y) 0 2 = 1 ∧ (y * x) 0 2 = 0
  rw [xy, yx]
  exact ⟨rfl, rfl⟩

example : ¬ ∃ p : T ⟶ firstOrderInfinitesimals A,
    p ≫ firstOrderInfinitesimals.ι A = point ≫ higherInfinitesimals.ι A 2 := by
  rintro ⟨p, hp⟩
  have hs := firstOrderInfinitesimals.comp_ι_mul_comp_ι A p
  rw [hp, coordinate] at hs
  have he : t * t = 0 := ConcreteCategory.congr_hom hs PUnit.unit
  rw [tt] at he
  have hz : (1 : ℤ) = 0 := congrArg (fun a : A ↦ a 0 2) he
  exact one_ne_zero hz

end ScalarMatrixOrderTwoTests
