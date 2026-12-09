/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleScalarAction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
A varying nonunit scalar on an order-two tuple over `ZMod 72` annihilates a different
nonzero coordinate at each Boolean point, while the other coordinate stays nonzero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj MonObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectiveScalar

open higherInfinitesimalsTuple (coord scale lift_scale_coord)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 72
private abbrev D := higherInfinitesimalsTuple R 2 2

private def inputValue (index : Fin 2) : R := if index = 0 then 18 else 24
private def entry (index : Fin 2) : Bool ⟶ R := ↾fun _ ↦ inputValue index

private theorem cubic (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  have h : ∀ a b c : Fin 2, inputValue a * inputValue b * inputValue c = 0 := by decide
  exact h (word 0) (word 1) (word 2)

private def point : Bool ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry cubic
private def scalar : Bool ⟶ R := ↾fun stage ↦ if stage then 4 else 3
private def scaled : Bool ⟶ D := CartesianMonoidalCategory.lift scalar point ≫ scale R 2 2
private def read (p : Bool ⟶ D) (stage : Bool) (index : Fin 2) : R :=
  (p ≫ coord R 2 2 index) stage

private theorem read_input (stage : Bool) (index : Fin 2) :
    read point stage index = inputValue index :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 2 2 entry cubic index) stage

private theorem read_scaled (stage : Bool) (index : Fin 2) :
    read scaled stage index = scalar stage * read point stage index := by
  unfold read scaled
  rw [Category.assoc, lift_scale_coord]
  rfl

/-- The inputs are nonzero, and the first input has nonzero square. -/
example (stage : Bool) : read point stage 0 = 18 ∧ read point stage 1 = 24 ∧
    read point stage 0 ^ 2 = 36 ∧ read point stage 0 ^ 2 ≠ 0 := by
  rw [read_input stage 0, read_input stage 1]
  decide

private theorem false_first : read scaled false 0 = 54 := by
  rw [read_scaled, read_input]
  decide

private theorem false_second : read scaled false 1 = 0 := by
  rw [read_scaled, read_input]
  decide

private theorem true_first : read scaled true 0 = 0 := by
  rw [read_scaled, read_input]
  decide

private theorem true_second : read scaled true 1 = 24 := by
  rw [read_scaled, read_input]
  decide

/-- The two actual coordinate projections read opposite survival patterns. -/
example : (read scaled false 0, read scaled false 1) = (54, 0) ∧
    (read scaled true 0, read scaled true 1) = (0, 24) :=
  ⟨Prod.ext false_first false_second, Prod.ext true_first true_second⟩

private theorem not_unit_of_annihilation {s x : R} (hx : x ≠ 0) (kills : s * x = 0) :
    ¬ IsUnit s := by
  rintro ⟨u, rfl⟩
  apply hx
  have h := congrArg (fun z : R ↦ (↑u⁻¹ : R) * z) kills
  simpa only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] using h

/-- Each scalar is nonzero by its surviving coordinate and is not a unit by the
other, nonzero, input that it annihilates. -/
example (stage : Bool) : scalar stage ≠ 0 ∧ ¬ IsUnit (scalar stage) := by
  cases stage
  · constructor
    · intro h
      have hv := false_first
      rw [read_scaled, h, zero_mul] at hv
      exact (by decide : (0 : R) ≠ 54) hv
    · apply not_unit_of_annihilation (x := read point false 1)
      · rw [read_input]
        decide
      · exact (read_scaled false 1).symm.trans false_second
  · constructor
    · intro h
      have hv := true_second
      rw [read_scaled, h, zero_mul] at hv
      exact (by decide : (0 : R) ≠ 24) hv
    · apply not_unit_of_annihilation (x := read point true 0)
      · rw [read_input]
        decide
      · exact (read_scaled true 0).symm.trans true_first

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectiveScalar
