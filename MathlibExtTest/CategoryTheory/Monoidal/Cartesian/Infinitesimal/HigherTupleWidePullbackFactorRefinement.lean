/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorRefinement
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import Mathlib.Tactic.FinCases

/-!
The four singleton blocks refine the three distinct two-factor blocks of cubic-zero pairs.
Two refined blocks retain factor `1` through different parents.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorRefinementTests

open HigherTupleWidePullbackFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def label : Fin 4 → Fin 3 := ![1, 1, 2, 0]
private def parent : Fin 4 → Fin 3 := ![0, 2, 1, 2]
private def fine (j : Fin 4) : Set (Fin 3) := {i | i = label j}

private theorem contained (j : Fin 4) : fine j ⊆ blocks (parent j) := by
  have h : ∀ j, label j ≠ parent j := by decide
  intro i hi
  change i = label j at hi
  exact hi ▸ h j

private theorem fineCover : ∀ i : Fin 3, ∃ j, i ∈ fine j := by
  intro i
  fin_cases i
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private abbrev finePiece (j : Fin 4) := cone (fine j)
private abbrev fineLimit (j : Fin 4) := limiting (fine j)
private abbrev fineOverlap (a b : Fin 4) := cone ↥(fine a ∩ fine b)
private abbrev fineOverlapLimit (a b : Fin 4) := limiting ↥(fine a ∩ fine b)
private abbrev fineIncl (a : Fin 4) (i : fine a) : blocks (parent a) :=
  ⟨i.val, contained a i.property⟩
private abbrev entry (a : Fin 4) : fine a := ⟨label a, rfl⟩

private abbrev refined := widePullbackTupleFactorFamilyRefine (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit fine parent contained finePiece fineOverlap fineLimit
  fineOverlapLimit datum

private abbrev fineComparison := widePullbackTupleFactorFamilyEquiv (T := T)
  (ringArrows (Fin 3)) 2 2 fine finePiece fineOverlap fineOverlapLimit fineCover full fullLimit
  fineLimit

private theorem refined_leg (a : Fin 4) (i : fine a) :
    refined.point a ≫ (finePiece a).π i = factorPoint false i.val := by
  change (localInput (parent a) ≫ select (fineIncl a)) ≫ (finePiece a).π i = _
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor (incl (parent a)) false (fineIncl a i)

example : mixed (refined.point 0 ≫ (finePiece 0).π (entry 0)) = 256 ∧
    mixed (refined.point 1 ≫ (finePiece 1).π (entry 1)) = 256 ∧
    mixed (refined.point 2 ≫ (finePiece 2).π (entry 2)) = 128 ∧
    mixed (refined.point 3 ≫ (finePiece 3).π (entry 3)) = 384 := by
  rw [refined_leg, refined_leg, refined_leg, refined_leg]
  simp only [mixed, point_coord]
  decide

example : ((refined.point 0 ≫ (finePiece 0).π (entry 0)) ≫
      coord Factor 2 2 1) PUnit.unit = 32 ∧
    ((refined.point 1 ≫ (finePiece 1).π (entry 1)) ≫
      coord Factor 2 2 0) PUnit.unit = 24 := by
  rw [refined_leg, refined_leg]
  simp only [point_coord]
  decide

example : ((refined.point 2 ≫ (finePiece 2).base) ≫ coord Base 2 2 0) PUnit.unit = 8 := by
  change (((localInput (parent 2) ≫ select (fineIncl 2)) ≫ (finePiece 2).base) ≫
    coord Base 2 2 0) PUnit.unit = _
  rw [Category.assoc (localInput (parent 2)), widePullbackTupleFactorMap_base]
  rw [show localInput (parent 2) ≫ (piece (parent 2)).base = basePoint from
    input_base (incl (parent 2)) false, point_coord]
  decide

private theorem new_inverse (i : Fin 3) :
    fineComparison.symm refined ≫ full.π i = factorPoint false i := by
  change glueFamily (ringArrows (Fin 3)) 2 2 fine finePiece fineOverlap fineOverlapLimit
    fineCover full fullLimit refined ≫ full.π i = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_π]
  unfold chosenLeg
  exact refined_leg (Classical.choose (fineCover i)) ⟨i, Classical.choose_spec (fineCover i)⟩

example : mixed (comparison.symm datum ≫ full.π 0) = 384 ∧
    mixed (comparison.symm datum ≫ full.π 1) = 256 ∧
    mixed (comparison.symm datum ≫ full.π 2) = 128 := by
  rw [backward, backward, backward]
  simp only [mixed, point_coord]
  decide

example : mixed (fineComparison.symm refined ≫ full.π 0) = 384 ∧
    mixed (fineComparison.symm refined ≫ full.π 1) = 256 ∧
    mixed (fineComparison.symm refined ≫ full.π 2) = 128 := by
  rw [new_inverse, new_inverse, new_inverse]
  simp only [mixed, point_coord]
  decide

example : fineComparison.symm refined = comparison.symm datum :=
  widePullbackTupleFactorFamilyEquiv_refine (ringArrows (Fin 3)) 2 2 blocks piece overlap
    overlapLimit fine parent contained finePiece fineOverlap fineLimit fineOverlapLimit
    cover fineCover full fullLimit pieceLimit datum

end HigherTupleWidePullbackFactorRefinementTests
