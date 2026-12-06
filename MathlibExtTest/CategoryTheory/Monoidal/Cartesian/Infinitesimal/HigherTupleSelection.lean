/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! # Coordinate selection on an order-two tuple over `ZMod 8` -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleSelectionTest

open higherInfinitesimalsTuple (coord select select_coord select_comp)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev T := 𝟙_ Type
private def value (j : Fin 2) : R := if j = 0 then 2 else 0
private def coords (j : Fin 2) : T ⟶ R := ↾fun _ ↦ value j

private theorem tuple_equations (word : Fin 3 → Fin 2) : (∏ j, coords (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change value (word 0) * value (word 1) * value (word 2) = 0
  have h (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases h (word 0) with h₀ | h₀ <;> rcases h (word 1) with h₁ | h₁ <;>
    rcases h (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private def point : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 coords tuple_equations
private def read (p : T ⟶ D) (j : Fin 2) : R := (p ≫ coord R 2 2 j) PUnit.unit

private theorem read_point (j : Fin 2) : read point j = value j :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 2 2 coords tuple_equations j)
    PUnit.unit

private theorem read_select (p : T ⟶ D) (f : Fin 2 → Fin 2) (j : Fin 2) :
    read (p ≫ select R 2 f) j = read p (f j) := by
  unfold read
  rw [Category.assoc, select_coord]

private abbrev swap : Fin 2 → Fin 2 := Equiv.swap 0 1
private abbrev repeatFirst : Fin 2 → Fin 2 := fun _ ↦ 0
private abbrev repeatSecond : Fin 2 → Fin 2 := fun _ ↦ 1

example : read (point ≫ select R 2 swap) 0 = 0 ∧ read (point ≫ select R 2 swap) 1 = 2 := by
  have h₀ : swap 0 = 1 := Equiv.swap_apply_left 0 1
  have h₁ : swap 1 = 0 := Equiv.swap_apply_right 0 1
  simp only [read_select, h₀, h₁, read_point]
  decide

private def mixed (p : T ⟶ D) : R := read p 0 * read p 1

example : mixed point = 0 := by
  unfold mixed
  rw [read_point, read_point]
  decide

private theorem repeated_mixed : mixed (point ≫ select R 2 repeatFirst) = 4 := by
  simp only [mixed, read_select, read_point]
  decide

example : mixed (point ≫ select R 2 repeatFirst) ≠ 0 := by
  rw [repeated_mixed]
  decide

private theorem swap_then_repeat : select R 2 swap ≫ select R 2 repeatFirst =
    select R 2 repeatSecond :=
  (select_comp R 2 swap repeatFirst).trans
    (congrArg (select R 2) (funext fun _ ↦ Equiv.swap_apply_left 0 1))

example : mixed (point ≫ select R 2 swap ≫ select R 2 repeatFirst) = 0 := by
  rw [swap_then_repeat]
  simp only [mixed, read_select, read_point]
  decide

example : mixed (point ≫ select R 2 repeatFirst ≫ select R 2 swap) = 4 := by
  rw [select_comp]
  exact repeated_mixed

end HigherTupleSelectionTest
