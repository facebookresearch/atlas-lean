/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackVertexSetEdgeDigraphInstance) :
    feedbackVertexSetEdgeDigraphDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackVertexSetEdgeDigraphFeasible i := by
  simp [feedbackVertexSetEdgeDigraphDec, bitDecode_bitEncode]

/-- One arc `x → y` is the only vertex of its line digraph. -/
example :
    feedbackVertexSetEdgeDigraphDec (bitEncode ((1, [], 1) : FeedbackVertexSetEdgeDigraphInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨by simp, by simp⟩, ⟨2, fun _ => 0, fun _ => 1,
    fun a b _ => Subsingleton.elim a b, fun a b => by simp⟩, by decide, by decide⟩,
    Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩

/-- The two 2-cycles `0 ⇄ 1` and `2 ⇄ 3`, with the bound `1`: the line digraph of the 2-cycles
`x ⇄ y` and `z ⇄ w`. -/
private abbrev twoCycles : FeedbackVertexSetEdgeDigraphInstance :=
  (4, [(0, 1), (1, 0), (2, 3), (3, 2)], 1)

/-- One vertex cannot meet both of two disjoint 2-cycles. -/
example :
    WellFormed twoCycles ∧ feedbackVertexSetEdgeDigraphDec (bitEncode twoCycles) = false := by
  have hw : WellFormed twoCycles := by
    refine ⟨by decide, ⟨4, ![0, 1, 2, 3], ![1, 0, 3, 2], fun a b h => ?_, fun a b => ?_⟩,
      by decide, by decide⟩
    · have := congrArg Prod.fst h
      fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases a <;> fin_cases b <;> decide
  have hf : ¬ FeedbackVertexSetEdgeDigraphFeasible twoCycles := by
    rintro ⟨S, hS, h⟩
    obtain ⟨j, hj⟩ := h 1 ![0, 1, 0] ⟨rfl, fun i => by fin_cases i <;> simp [Arc]⟩
    obtain ⟨k, hk⟩ := h 1 ![2, 3, 2] ⟨rfl, fun i => by fin_cases i <;> simp [Arc]⟩
    have hS' : S.card ≤ 1 := hS
    fin_cases j <;> fin_cases k <;> simp at hj hk <;>
      exact absurd (Finset.card_le_one.1 hS' _ hj _ hk) (by decide)
  exact ⟨hw, by simp [feedbackVertexSetEdgeDigraphDec, bitDecode_bitEncode, hf]⟩

/-- A loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : FeedbackVertexSetEdgeDigraphInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackVertexSetEdgeDigraphDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetEdgeDigraphInstance) [true] = none := rfl
  simp [feedbackVertexSetEdgeDigraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph
