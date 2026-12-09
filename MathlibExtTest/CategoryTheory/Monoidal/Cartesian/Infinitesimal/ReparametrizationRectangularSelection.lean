/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Reparametrization
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic.FinCases

/-!
Apply a varying two-row weight matrix after either zero-padding or duplicating a coordinate.
An independent two-column matrix acts directly on the unselected dual-number point in each case.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.pairwiseInfinitesimals
open scoped CommRingObj RingObj

namespace RectangularWeightedSelectionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber ℤ
private abbrev Disk (n : ℕ) := pairwiseInfinitesimals R n
private abbrev WeightRows (n : ℕ) := Bool → Fin 2 → Fin n → ℤ

private def direction (coefficient : ℤ) : R := TrivSqZeroExt.inr coefficient
private def scalar (coefficient : ℤ) : R := TrivSqZeroExt.inl coefficient

private def inputColumn (stage : Bool) : Fin 2 → ℤ :=
  if stage then ![5, 7] else ![2, 3]

private def inputCoord (i : Fin 2) : Bool ⟶ R :=
  ↾fun stage ↦ direction (inputColumn stage i)

private theorem inputProductsZero (i j : Fin 2) : inputCoord i * inputCoord j = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  change direction (inputColumn stage i) * direction (inputColumn stage j) = 0
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

private def input : Bool ⟶ Disk 2 := liftPairwise R 2 inputCoord inputProductsZero

private def readCoord {n : ℕ} (point : Bool ⟶ Disk n) (stage : Bool) (j : Fin n) : R :=
  (point ≫ higherInfinitesimalsTuple.coord R 1 n j) stage

private theorem input_read (stage : Bool) (j : Fin 2) :
    readCoord input stage j = direction (inputColumn stage j) := by
  rw [readCoord, input, liftPairwise_coord]
  rfl

private abbrev pad : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]
private abbrev duplicate : Fin 3 → Option (Fin 2) := ![some 0, some 0, some 1]

private abbrev padded := input ≫ select R 2 3 pad
private abbrev duplicated := input ≫ select R 2 3 duplicate

private theorem selected_read (selector : Fin 3 → Option (Fin 2)) (stage : Bool) (j : Fin 3) :
    readCoord (input ≫ select R 2 3 selector) stage j =
      (selector j).elim 0 (readCoord input stage) := by
  rw [readCoord, Category.assoc, select_coord]
  cases selector j with
  | none =>
    simp only [Option.elim, AddMonObj.comp_zero]
    rfl
  | some i => rfl

private def paddedColumn (stage : Bool) : Fin 3 → ℤ :=
  if stage then ![5, 7, 0] else ![2, 3, 0]

private def duplicatedColumn (stage : Bool) : Fin 3 → ℤ :=
  if stage then ![5, 5, 7] else ![2, 2, 3]

private theorem padded_read (stage : Bool) (j : Fin 3) :
    readCoord padded stage j = direction (paddedColumn stage j) := by
  rw [padded, selected_read]
  cases stage <;> fin_cases j <;>
    simp [pad, paddedColumn, inputColumn, input_read, direction]

private theorem duplicated_read (stage : Bool) (j : Fin 3) :
    readCoord duplicated stage j = direction (duplicatedColumn stage j) := by
  rw [duplicated, selected_read]
  cases stage <;> fin_cases j <;>
    simp [duplicate, duplicatedColumn, inputColumn, input_read]

private def rectangular : WeightRows 3 := fun stage ↦
  if stage then ![![3, 5, 7], ![11, 13, 17]] else ![![2, 3, 5], ![7, 11, 13]]

private def paddedWeights : WeightRows 2 := fun stage ↦
  if stage then ![![3, 5], ![11, 13]] else ![![2, 3], ![7, 11]]

private def duplicatedWeights : WeightRows 2 := fun stage ↦
  if stage then ![![8, 7], ![24, 17]] else ![![5, 5], ![18, 13]]

private def weighted {n : ℕ} (weights : WeightRows n) (point : Bool ⟶ Disk n) : Bool ⟶ Disk 2 :=
  CartesianMonoidalCategory.lift (𝟙 Bool) point ≫
    parameterMap R n 2 Bool (fun row col ↦ ↾fun stage ↦ scalar (weights stage row col))

private theorem weightedTwo_read (weights : WeightRows 2) (point : Bool ⟶ Disk 2)
    (stage : Bool) (row : Fin 2) : readCoord (weighted weights point) stage row =
      scalar (weights stage row 0) * readCoord point stage 0 +
      scalar (weights stage row 1) * readCoord point stage 1 := by
  rw [readCoord, weighted, Category.assoc, parameterMap, reparametrize, liftPairwise_coord,
    Fin.sum_univ_two]
  rfl

private theorem weightedThree_read (weights : WeightRows 3) (point : Bool ⟶ Disk 3)
    (stage : Bool) (row : Fin 2) : readCoord (weighted weights point) stage row =
      scalar (weights stage row 0) * readCoord point stage 0 +
      (scalar (weights stage row 1) * readCoord point stage 1 +
       scalar (weights stage row 2) * readCoord point stage 2) := by
  rw [readCoord, weighted, Category.assoc, parameterMap, reparametrize, liftPairwise_coord,
    Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

private def paddedResult (stage : Bool) : Fin 2 → ℤ :=
  if stage then ![50, 146] else ![13, 47]

private def duplicatedResult (stage : Bool) : Fin 2 → ℤ :=
  if stage then ![89, 239] else ![25, 75]

example (stage : Bool) (row : Fin 2) :
    readCoord (weighted rectangular padded) stage row = direction (paddedResult stage row) ∧
    readCoord (weighted paddedWeights input) stage row = direction (paddedResult stage row) := by
  constructor
  · simp only [weightedThree_read, padded_read]
    cases stage <;> fin_cases row <;> apply TrivSqZeroExt.ext <;> decide
  · simp only [weightedTwo_read, input_read]
    cases stage <;> fin_cases row <;> apply TrivSqZeroExt.ext <;> decide

example (stage : Bool) (row : Fin 2) :
    readCoord (weighted rectangular duplicated) stage row = direction (duplicatedResult stage row) ∧
    readCoord (weighted duplicatedWeights input) stage row =
      direction (duplicatedResult stage row) := by
  constructor
  · simp only [weightedThree_read, duplicated_read]
    cases stage <;> fin_cases row <;> apply TrivSqZeroExt.ext <;> decide
  · simp only [weightedTwo_read, input_read]
    cases stage <;> fin_cases row <;> apply TrivSqZeroExt.ext <;> decide

end RectangularWeightedSelectionTest
