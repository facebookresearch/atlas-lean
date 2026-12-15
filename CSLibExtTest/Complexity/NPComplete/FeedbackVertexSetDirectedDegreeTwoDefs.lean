/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackVertexSetDirectedInstance) :
    feedbackVertexSetDirectedDegreeTwoDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  simp [feedbackVertexSetDirectedDegreeTwoDec, bitDecode_bitEncode]

/-- Taking every vertex into the set meets every directed cycle. -/
private theorem feasible_one (as : List (ℕ × ℕ)) : FeedbackVertexSetDirectedDegreeTwo.FeedbackVertexSetDirectedFeasible ((1, as, 1) : FeedbackVertexSetDirectedDegreeTwo.FeedbackVertexSetDirectedInstance) :=
  ⟨Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩

/-- One vertex without arcs is accepted with the bound `1`. -/
example :
    feedbackVertexSetDirectedDegreeTwoDec (bitEncode ((1, [], 1) : FeedbackVertexSetDirectedInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold SimpleArcs; decide, fun v hv => by simp, by decide, by decide⟩,
    feasible_one _⟩

/-- The two 2-cycles `0 ⇄ 1` and `2 ⇄ 3`, with the bound `1`. -/
private abbrev twoCycles : FeedbackVertexSetDirectedInstance := (4, [(0, 1), (1, 0), (2, 3), (3, 2)], 1)

/-- One vertex cannot meet both of two disjoint 2-cycles. -/
private theorem infeasible_twoCycles : ¬ FeedbackVertexSetDirectedFeasible twoCycles := by
  rintro ⟨S, hS, h⟩
  obtain ⟨j, hj⟩ := h 1 ![0, 1, 0] ⟨rfl, fun i => by fin_cases i <;> simp [Arc]⟩
  obtain ⟨k, hk⟩ := h 1 ![2, 3, 2] ⟨rfl, fun i => by fin_cases i <;> simp [Arc]⟩
  have hS' : S.card ≤ 1 := hS
  fin_cases j <;> fin_cases k <;> simp at hj hk <;>
    exact absurd (Finset.card_le_one.1 hS' _ hj _ hk) (by decide)

/-- Two disjoint 2-cycles need two vertices, so the bound `1` fails. -/
example :
    WellFormed twoCycles ∧ feedbackVertexSetDirectedDegreeTwoDec (bitEncode twoCycles) = false := by
  have hw : WellFormed twoCycles := by
    refine ⟨by unfold SimpleArcs; decide, fun v hv => ?_, by decide, by decide⟩
    interval_cases v <;> decide
  exact ⟨hw, by simp [feedbackVertexSetDirectedDegreeTwoDec, bitDecode_bitEncode,
    infeasible_twoCycles]⟩

/-- A vertex with three outgoing arcs exceeds the degree bound `2`. -/
example : ¬ DegreeAtMost ((4, [(0, 1), (0, 2), (0, 3)], 1) : FeedbackVertexSetDirectedInstance) 2 :=
  fun h => absurd (h 0 (by decide)).2 (by decide)

/-- A loop is malformed. -/
example :
    feedbackVertexSetDirectedDegreeTwoDec
        (bitEncode ((1, [(0, 0)], 1) : FeedbackVertexSetDirectedInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : FeedbackVertexSetDirectedInstance) :=
    fun h => absurd h.1 (by unfold SimpleArcs; decide)
  simp [feedbackVertexSetDirectedDegreeTwoDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackVertexSetDirectedDegreeTwoDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetDirectedInstance) [true] = none := rfl
  simp [feedbackVertexSetDirectedDegreeTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
