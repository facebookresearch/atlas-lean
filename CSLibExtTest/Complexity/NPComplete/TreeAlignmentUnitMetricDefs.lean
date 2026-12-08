/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreeAlignmentUnitMetricDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : TreeAlignmentUnitMetricInstance) :
    treeAlignmentUnitMetricDec (bitEncode i) = true ↔ WellFormed i ∧ TreeAlignmentUnitMetricFeasible i := by
  simp [treeAlignmentUnitMetricDec, bitDecode_bitEncode]

/-- A root `0` with leaves `1` and `2`, both labelled `[0]`, over a two-letter alphabet. -/
private abbrev cherry (K : ℕ) : TreeAlignmentUnitMetricInstance := (2, [0, 0], [(1, [0]), (2, [0])], K)

/-- `children` counts the vertices whose parent is `v`. -/
example : children (cherry 0) 0 = 2 ∧ children (cherry 0) 1 = 0 := by decide

/-- `editDist` is the edit distance: equal strings are at distance `0`, different ones are not,
and the empty string is at distance `2` from `[0, 1]`. -/
example : editDist [0] [0] = 0 ∧ editDist [0] [1] ≠ 0 ∧ editDist [] [0, 1] = 2 :=
  ⟨Cslib.Algorithms.Lean.editDistance_self _,
    fun h => absurd ((Cslib.Algorithms.Lean.editDistance_eq_zero_iff _ _).1 h) (by decide),
    Cslib.Algorithms.Lean.editDistance_nil_left _⟩

/-- The cost of a labelling of the cherry sums the distances from the two leaves to the root. -/
private theorem cost_cherry (K : ℕ) (lab : ℕ → List ℕ) :
    cost (cherry K) lab = editDist (lab 1) (lab 0) + editDist (lab 2) (lab 0) := by
  simp [cost, List.range_succ]

/-- Labelling the root `[0]` as well costs nothing. -/
example : treeAlignmentUnitMetricDec (bitEncode (cherry 0)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ => [0], fun v _ a ha => ?_,
    fun q hq => ?_, ?_⟩
  · simp at ha
    simp [ha]
  · simp at hq
    rcases hq with rfl | rfl <;> rfl
  · rw [cost_cherry]
    simp [editDist, Cslib.Algorithms.Lean.editDistance_self]

/-- Leaves labelled `[0]` and `[1]` cannot both match the root's label, so the bound `0` fails. -/
example :
    WellFormed ((2, [0, 0], [(1, [0]), (2, [1])], 0) : TreeAlignmentUnitMetricInstance) ∧
      treeAlignmentUnitMetricDec (bitEncode ((2, [0, 0], [(1, [0]), (2, [1])], 0) :
        TreeAlignmentUnitMetricInstance)) = false := by
  have hf : ¬ TreeAlignmentUnitMetricFeasible
      ((2, [0, 0], [(1, [0]), (2, [1])], 0) : TreeAlignmentUnitMetricInstance) := by
    rintro ⟨lab, -, hlab, hK⟩
    have h1 := hlab (1, [0]) (by simp)
    have h2 := hlab (2, [1]) (by simp)
    simp only at h1 h2
    have hc : cost ((2, [0, 0], [(1, [0]), (2, [1])], 0) : TreeAlignmentUnitMetricInstance) lab =
        editDist (lab 1) (lab 0) + editDist (lab 2) (lab 0) := by
      simp [cost, List.range_succ]
    have hK0 : editDist (lab 1) (lab 0) + editDist (lab 2) (lab 0) ≤ 0 := by
      rw [← hc]
      exact hK
    have e1 := (Cslib.Algorithms.Lean.editDistance_eq_zero_iff _ _).1
      (show editDist (lab 1) (lab 0) = 0 by omega)
    have e2 := (Cslib.Algorithms.Lean.editDistance_eq_zero_iff _ _).1
      (show editDist (lab 2) (lab 0) = 0 by omega)
    rw [h1] at e1
    rw [h2, ← e1] at e2
    exact absurd e2 (by decide)
  exact ⟨by unfold WellFormed; decide,
    by simp [treeAlignmentUnitMetricDec, bitDecode_bitEncode, hf]⟩

/-- A one-letter alphabet is malformed. -/
example :
    treeAlignmentUnitMetricDec (bitEncode ((1, [0, 0], [(1, [0]), (2, [0])], 0) :
      TreeAlignmentUnitMetricInstance)) = false := by
  have hw : ¬ WellFormed ((1, [0, 0], [(1, [0]), (2, [0])], 0) :
      TreeAlignmentUnitMetricInstance) := by
    unfold WellFormed; decide
  simp [treeAlignmentUnitMetricDec, bitDecode_bitEncode, hw]

/-- A vertex with one child, and an unlabelled leaf, are malformed. -/
example : ¬ WellFormed ((2, [0], [(1, [0])], 0) : TreeAlignmentUnitMetricInstance) ∧
    ¬ WellFormed ((2, [0, 0], [(1, [0])], 0) : TreeAlignmentUnitMetricInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : treeAlignmentUnitMetricDec [true] = false := by
  have h : bitDecode (α := TreeAlignmentUnitMetricInstance) [true] = none := rfl
  simp [treeAlignmentUnitMetricDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric
