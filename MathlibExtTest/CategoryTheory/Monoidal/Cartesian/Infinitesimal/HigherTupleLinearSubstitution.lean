/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearSubstitution
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Over `ZMod 27`, the order-two tuple `(3,6)` is sent to `(15,6)` by the matrix with rows
`(1,2)` and `(5,3)`. Its mixed quadratic word is `9`, while dropping the off-diagonal
coefficients makes that word zero. The term using both off-diagonal coefficients is nonzero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleLinearSubstitutionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2

private def inputValue (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ inputValue i

private theorem inputWords (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  have h : ∀ i j k : Fin 2, inputValue i * inputValue j * inputValue k = 0 := by decide
  exact h (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry inputWords

private theorem input_read (i : Fin 2) : (input ≫ coord R 2 2 i) PUnit.unit = inputValue i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 2 2 entry inputWords i)
    PUnit.unit

private def matrixValue (b : Bool) (j i : Fin 2) : R :=
  if j = 0 then
    if i = 0 then 1 else if b then 2 else 0
  else
    if i = 0 then if b then 5 else 0 else 3

private def matrix (j i : Fin 2) : (Bool : Type) ⟶ R := ↾fun b ↦ matrixValue b j i
private def parameter (b : Bool) : T ⟶ (Bool : Type) := ↾fun _ ↦ b

private def output (b : Bool) : T ⟶ D :=
  CartesianMonoidalCategory.lift (parameter b) input ≫ linearSubstitutionMap R 2 Bool matrix

private def read (b : Bool) (j : Fin 2) : R := (output b ≫ coord R 2 2 j) PUnit.unit

private theorem read_row (b : Bool) (j : Fin 2) : read b j =
    matrixValue b j 0 * inputValue 0 + matrixValue b j 1 * inputValue 1 := by
  have h := lift_linearSubstitutionMap_coord R 2 (parameter b) matrix input j
  rw [Fin.sum_univ_two] at h
  have hv := ConcreteCategory.congr_hom h PUnit.unit
  change read b j = matrixValue b j 0 * (input ≫ coord R 2 2 0) PUnit.unit +
    matrixValue b j 1 * (input ≫ coord R 2 2 1) PUnit.unit at hv
  rw [input_read, input_read] at hv
  exact hv

example : (read true 0, read true 1) = (15, 6) := by
  rw [read_row, read_row]
  decide

example : (read false 0, read false 1) = (3, 18) := by
  rw [read_row, read_row]
  decide

example : read true 0 * read true 1 = 9 ∧ read false 0 * read false 1 = 0 := by
  rw [read_row, read_row, read_row, read_row]
  decide

example : read true 0 * read true 1 ≠ 0 := by
  rw [read_row, read_row]
  decide

/-- The product of the two off-diagonal terms survives in the quadratic expansion. -/
example : (matrixValue true 0 1 * (input ≫ coord R 2 2 1) PUnit.unit) *
    (matrixValue true 1 0 * (input ≫ coord R 2 2 0) PUnit.unit) = 18 := by
  rw [input_read, input_read]
  decide

/-- The actual substituted tuple satisfies the cubic word with a repeated second label. -/
example : read true 0 * read true 1 * read true 1 = 0 := by
  let word : Fin 3 → Fin 2 := ![0, 1, 1]
  have h := prod_coord R 2 2 (output true) word
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

end HigherTupleLinearSubstitutionTest
