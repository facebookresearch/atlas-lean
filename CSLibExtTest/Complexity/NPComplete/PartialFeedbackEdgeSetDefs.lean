/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialFeedbackEdgeSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `1`, cycle-length bound `2`. -/
private abbrev edge : PartialFeedbackEdgeSetInstance := (2, [(0, 1)], 1, 2)

example (i : PartialFeedbackEdgeSetInstance) :
    partialFeedbackEdgeSetDec (bitEncode i) = true ↔
      WellFormed i ∧ PartialFeedbackEdgeSetFeasible i := by
  simp [partialFeedbackEdgeSetDec, bitDecode_bitEncode]

/-- A cycle has length at least `3`, so with `L = 2` the empty edge set meets every cycle that
counts. -/
private theorem edge_feasible : PartialFeedbackEdgeSetFeasible edge :=
  ⟨∅, by simp, by simp, fun _ c hc hl => absurd (hc.three_le_length.trans hl) (by decide)⟩

/-- The decision problem accepts the encoding of `edge`. -/
example : partialFeedbackEdgeSetDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [partialFeedbackEdgeSetDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Malformed: `L` above the number of vertices, `K` above the number of edges, or `K = 0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 1, 3) : PartialFeedbackEdgeSetInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 2, 2) : PartialFeedbackEdgeSetInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0, 2) : PartialFeedbackEdgeSetInstance) := by
  unfold WellFormed; decide

/-- An edge set that is not a subset of the edges is not a witness: `s(0, 0)` is no edge. -/
example : ¬ ((↑({s(⟨0, by decide⟩, ⟨0, by decide⟩)} : Finset (Sym2 (Fin 2))) :
    Set (Sym2 (Fin 2))) ⊆ (Graph edge).edgeSet) := fun h => by
  have := h (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  simp at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : partialFeedbackEdgeSetDec [true] = false := by
  have h : bitDecode (α := PartialFeedbackEdgeSetInstance) [true] = none := rfl
  simp [partialFeedbackEdgeSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSet
