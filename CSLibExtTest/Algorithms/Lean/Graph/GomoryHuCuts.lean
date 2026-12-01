/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.GomoryHuCuts
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Minimum s-t cuts: finite regression checks -/

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
  (IsSTCut isSTCut_iff cutCapacity cutCapacity_singleton cutCapacity_compl_of_symmetric
    cutCapacity_insert_sub_singleton)
open MaxNTimesCoverage (IsSubmodular)

private theorem cut_iff {X : Finset (Fin 3)} :
    IsSTCut 0 2 X ↔ X = {0} ∨ X = {0, 1} := by
  rw [isSTCut_iff]
  constructor
  · rintro ⟨h0, h2⟩
    by_cases h1 : 1 ∈ X
    · right
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · left
      ext i
      fin_cases i <;> simp [h0, h1, h2]
  · rintro (rfl | rfl) <;> decide

-- The only edges are 0--1 (weight a) and 1--2 (weight b).
private def pathWeights (a b : ℝ) (u v : Fin 3) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then a
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then b else 0

private theorem pathWeights_symm (a b : ℝ) (u v : Fin 3) :
    pathWeights a b u v = pathWeights a b v u := by
  fin_cases u <;> fin_cases v <;> rfl

-- By enumerating crossing edges, {0} costs a and {0,1} costs b.
private theorem path_cut_zero (a b : ℝ) : cutCapacity (pathWeights a b) {0} = a := by
  rw [cutCapacity_singleton, show (univ : Finset (Fin 3)) \ {0} = {1, 2} by decide]
  simp [pathWeights]

private theorem path_cut_zero_one (a b : ℝ) : cutCapacity (pathWeights a b) {0, 1} = b := by
  rw [← show (univ : Finset (Fin 3)) \ {2} = {0, 1} by decide,
    ← cutCapacity_compl_of_symmetric (pathWeights_symm a b), cutCapacity_singleton,
    show (univ : Finset (Fin 3)) \ {2} = {0, 1} by decide]
  simp [pathWeights]

private theorem min_path_zero_iff (a b : ℝ) :
    IsMinimumSTCut (cutCapacity (pathWeights a b)) 0 2 {0} ↔ a ≤ b := by
  rw [isMinimumSTCut_iff]
  simp only [path_cut_zero]
  constructor
  · intro h
    simpa only [path_cut_zero_one] using h.2 {0, 1} (cut_iff.mpr (Or.inr rfl))
  · intro h
    refine ⟨cut_iff.mpr (Or.inl rfl), fun Y hY => ?_⟩
    rcases cut_iff.mp hY with rfl | rfl
    · rw [path_cut_zero]
    · rwa [path_cut_zero_one]

private theorem min_path_zero_one_iff (a b : ℝ) :
    IsMinimumSTCut (cutCapacity (pathWeights a b)) 0 2 {0, 1} ↔ b ≤ a := by
  rw [isMinimumSTCut_iff]
  simp only [path_cut_zero_one]
  constructor
  · intro h
    simpa only [path_cut_zero] using h.2 {0} (cut_iff.mpr (Or.inl rfl))
  · intro h
    refine ⟨cut_iff.mpr (Or.inr rfl), fun Y hY => ?_⟩
    rcases cut_iff.mp hY with rfl | rfl
    · rwa [path_cut_zero]
    · rw [path_cut_zero_one]

-- Two distinct cuts can both minimize, and both have independently computed cost 2.
example : IsMinimumSTCut (cutCapacity (pathWeights 2 2)) 0 2 {0} ∧
    IsMinimumSTCut (cutCapacity (pathWeights 2 2)) 0 2 {0, 1} ∧
    ({0} : Finset (Fin 3)) ≠ {0, 1} :=
  ⟨(min_path_zero_iff 2 2).mpr le_rfl, (min_path_zero_one_iff 2 2).mpr le_rfl, by decide⟩

-- A cheaper cut on the same oriented terminal pair rules out the other cut.
example (X : Finset (Fin 3)) :
    IsMinimumSTCut (cutCapacity (pathWeights 5 2)) 0 2 X ↔ X = {0, 1} := by
  constructor
  · intro hX
    rcases cut_iff.mp (isMinimumSTCut_iff.mp hX).1 with rfl | h
    · have hbad := (min_path_zero_iff 5 2).mp hX
      norm_num at hbad
    · exact h
  · rintro rfl
    exact (min_path_zero_one_iff 5 2).mpr (by norm_num)

-- Client: the numerical value is 2, from either of the minimizing sides.
example : minSTCutValue (cutCapacity (pathWeights 2 2)) 0 2 (by decide) = 2 :=
  (minSTCutValue_eq (by decide) ((min_path_zero_iff 2 2).mpr le_rfl)).trans (path_cut_zero 2 2)

example : minSTCutValue (cutCapacity (pathWeights 2 2)) 0 2 (by decide) = 2 :=
  (minSTCutValue_eq (by decide) ((min_path_zero_one_iff 2 2).mpr le_rfl)).trans
    (path_cut_zero_one 2 2)

private def signedObjective (X : Finset (Fin 3)) : ℤ :=
  if X = {0, 1} then -2 else if X = {0} then 4 else -10

-- Values below -2 occur only on infeasible sets. No symmetry is needed to minimize.
example : IsMinimumSTCut signedObjective 0 2 {0, 1} := by
  refine isMinimumSTCut_iff.mpr ⟨cut_iff.mpr (Or.inr rfl), fun Y hY => ?_⟩
  rcases cut_iff.mp hY with rfl | rfl <;> decide

example : ¬ IsSymmetricSetFunction signedObjective := by
  intro h
  have := isSymmetricSetFunction_iff.mp h ({0, 1} : Finset (Fin 3))
  exact (by decide : signedObjective (univ \ {0, 1}) ≠ signedObjective {0, 1}) this

example : ¬ IsMinimumSTCut signedObjective 0 2 ∅ := by
  intro h
  simpa using (isSTCut_iff.mp (isMinimumSTCut_iff.mp h).1).1

example (X : Finset (Fin 3)) : ¬ IsMinimumSTCut signedObjective 0 0 X := by
  intro h
  obtain ⟨h0, hn0⟩ := isSTCut_iff.mp (isMinimumSTCut_iff.mp h).1
  exact hn0 h0

-- Check that the complementary side has exactly the same weight (two different sets).
example : cutCapacity (pathWeights 5 2) (univ \ {0, 1}) = 2 := by
  rw [← cutCapacity_compl_of_symmetric (pathWeights_symm 5 2), path_cut_zero_one]

-- Adding the middle vertex gains four less when the right endpoint is already present.
example :
    cutCapacity (pathWeights 5 2) {1, 0, 2} - cutCapacity (pathWeights 5 2) {0, 2} + 4 =
      cutCapacity (pathWeights 5 2) {1, 0} - cutCapacity (pathWeights 5 2) {0} := by
  have hs := cutCapacity_insert_sub_singleton (pathWeights_symm 5 2)
    (S := {0}) (x := 1) (by decide)
  have ht := cutCapacity_insert_sub_singleton (pathWeights_symm 5 2)
    (S := {0, 2}) (x := 1) (by decide)
  norm_num [pathWeights] at hs ht
  linarith only [hs, ht]

example : IsSymmetricSetFunction (cutCapacity (pathWeights 5 2)) ∧
    IsSubmodular (cutCapacity (pathWeights 5 2)) := by
  apply cutCapacity_symmetric_submodular (pathWeights_symm 5 2)
  intro u v
  fin_cases u <;> fin_cases v <;> simp [pathWeights]

end Cslib.Algorithms.Lean.Graph
