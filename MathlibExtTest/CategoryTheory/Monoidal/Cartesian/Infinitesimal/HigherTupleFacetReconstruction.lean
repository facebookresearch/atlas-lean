/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFacetReconstruction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj DualNumber

namespace HigherTupleFacetReconstructionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber (ZMod 4)
private abbrev T := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 1 n
private abbrev labels {n : ℕ} (i : Fin (n + 1)) : Fin n → Fin (n + 1) := i.succAbove

private def point {n : ℕ} (x : Fin n → R) (hx : ∀ i j, x i * x j = 0) : T ⟶ D n :=
  lift R 1 n (fun i ↦ ↾fun _ ↦ x i) (by
    intro word
    rw [Fin.prod_univ_two]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ hx (word 0) (word 1)))

private theorem point_coord {n : ℕ} (x : Fin n → R) (hx : ∀ i j, x i * x j = 0) (i : Fin n) :
    point x hx ≫ coord R 1 n i = (↾fun _ ↦ x i) :=
  lift_coord R 1 n _ _ i

private def goodValue (i : Fin 3) : R := TrivSqZeroExt.inr (![1, 2, 3] i : ZMod 4)

private theorem goodSq (i j : Fin 3) : goodValue i * goodValue j = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

private def goodLocal (i : Fin 3) : T ⟶ D 2 :=
  point (goodValue ∘ labels i) (fun j j' ↦ goodSq (labels i j) (labels i j'))

private theorem goodLocal_coord (i : Fin 3) (j : Fin 2) :
    goodLocal i ≫ coord R 1 2 j = (↾fun _ ↦ goodValue (labels i j)) :=
  point_coord _ _ _

private theorem goodAgree : CoordinateCompatible R 1 (labels (n := 2)) goodLocal := by
  intro i i' j j' he
  rw [goodLocal_coord, goodLocal_coord, he]

private def rebuilt : T ⟶ D 3 :=
  reconstructFromCover R 1 (labels (n := 2))
    (omittedOne_coversWords (by decide)) goodLocal goodAgree

private theorem rebuilt_read (i : Fin 3) (j : Fin 2) :
    rebuilt ≫ coord R 1 3 (labels i j) = (↾fun _ ↦ goodValue (labels i j)) := by
  unfold rebuilt
  rw [reconstructFromCover_coord, goodLocal_coord]

-- Every possible chosen local read comes from the given value at its source label.
private theorem literalRebuiltRead (j : Fin 3) :
    rebuilt ≫ coord R 1 3 j = (↾fun _ ↦ goodValue j) := by
  unfold rebuilt reconstructFromCover
  rw [lift_coord]
  unfold gluedCoord
  dsimp only
  let h : CoversWords 1 (labels (n := 2)) := omittedOne_coversWords (by decide)
  have hj := (label_covered h j).choose_spec.choose_spec
  rw [goodLocal_coord, hj]

example : ((rebuilt ≫ coord R 1 3 0) PUnit.unit).snd = 1 ∧
    ((rebuilt ≫ coord R 1 3 1) PUnit.unit).snd = 2 ∧
    ((rebuilt ≫ coord R 1 3 2) PUnit.unit).snd = 3 := by
  rw [literalRebuiltRead 0, literalRebuiltRead 1, literalRebuiltRead 2]
  exact ⟨rfl, rfl, rfl⟩

-- The actual proper-facet restrictions are read by the original selector.
example (i : Fin 3) (j : Fin 2) :
    rebuilt ≫ select R 1 (labels i) ≫ coord R 1 2 j = goodLocal i ≫ coord R 1 2 j := by
  rw [select_coord, literalRebuiltRead, goodLocal_coord]

-- Read two different proper facets of the actual reconstruction.
example : ((rebuilt ≫ select R 1 (labels (2 : Fin 3)) ≫ coord R 1 2 0) PUnit.unit).snd = 1 := by
  rw [select_coord, rebuilt_read]
  rfl

example : ((rebuilt ≫ select R 1 (labels (0 : Fin 3)) ≫ coord R 1 2 1) PUnit.unit).snd = 3 := by
  rw [select_coord, rebuilt_read]
  rfl

-- The unassembled tuple is also constructed as a native lift and read directly.
private def direct : T ⟶ D 3 := point goodValue goodSq

example : ((direct ≫ coord R 1 3 1) PUnit.unit).snd = 2 := by
  rw [direct, point_coord]
  rfl

-- Read the independent native lift along the same two proper facets.
example : ((direct ≫ select R 1 (labels (2 : Fin 3)) ≫ coord R 1 2 0) PUnit.unit).snd = 1 ∧
    ((direct ≫ select R 1 (labels (0 : Fin 3)) ≫ coord R 1 2 1) PUnit.unit).snd = 3 := by
  simp only [select_coord, direct, point_coord]
  exact ⟨rfl, rfl⟩

example : rebuilt = direct := by
  apply hom_ext R 1 3
  intro j
  fin_cases j
  · exact (rebuilt_read 2 0).trans (point_coord goodValue goodSq 0).symm
  · exact (rebuilt_read 2 1).trans (point_coord goodValue goodSq 1).symm
  · exact (rebuilt_read 0 1).trans (point_coord goodValue goodSq 2).symm

private def badValue : Fin 2 → R := ![TrivSqZeroExt.inl (2 : ZMod 4), ε]

private theorem badSq (i : Fin 2) : badValue i * badValue i = 0 := by
  fin_cases i
  · rfl
  · exact DualNumber.eps_mul_eps

private theorem badMixed : badValue 0 * badValue 1 ≠ 0 := by
  intro h
  have hs := congrArg (fun z : R ↦ z.snd) h
  change (2 : ZMod 4) = 0 at hs
  exact (by decide : (2 : ZMod 4) ≠ 0) hs

private def badLocal (i : Fin 2) : T ⟶ D 1 :=
  point (badValue ∘ labels i) (fun j j' ↦ by
    rw [Subsingleton.elim j' j]
    exact badSq (labels i j))

private theorem badLocal_coord (i : Fin 2) (j : Fin 1) :
    badLocal i ≫ coord R 1 1 j = (↾fun _ ↦ badValue (labels i j)) :=
  point_coord _ _ _

-- Both singleton facets are actual local points and agree on all shared coordinates.
example : CoordinateCompatible R 1 (labels (n := 1)) badLocal := by
  intro i i' j j' he
  rw [badLocal_coord, badLocal_coord, he]

-- The original mixed-word equation, not a cover criterion, obstructs a global point.
example : ¬ ∃ x : T ⟶ D 2, ∀ i : Fin 2, x ≫ select R 1 (labels i) = badLocal i := by
  rintro ⟨x, hx⟩
  have read (i : Fin 2) : x ≫ coord R 1 2 (labels i 0) = (↾fun _ ↦ badValue (labels i 0)) := by
    rw [← select_coord R 1 (labels i) 0, ← Category.assoc, hx, badLocal_coord]
  have h₀ : x ≫ coord R 1 2 0 = (↾fun _ ↦ badValue 0) := read 1
  have h₁ : x ≫ coord R 1 2 1 = (↾fun _ ↦ badValue 1) := read 0
  have h := prod_coord R 1 2 x (id : Fin 2 → Fin 2)
  rw [Fin.prod_univ_two, id_eq, id_eq, h₀, h₁] at h
  exact badMixed (ConcreteCategory.congr_hom h PUnit.unit)

end HigherTupleFacetReconstructionTest
