/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialFeedbackEdgeSetFixedLDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetFixedL

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSet

/-- Two vertices joined by an edge, bound `1`. -/
private abbrev edge : FixedLInstance := (2, [(0, 1)], 1)

example (L : ℕ) (i : FixedLInstance) :
    fixedLDec L (bitEncode i) = true ↔
      WellFormed (withBound i L) ∧ PartialFeedbackEdgeSetFeasible (withBound i L) := by
  simp [fixedLDec, bitDecode_bitEncode]

/-- `withBound` puts the fixed cycle-length bound last. -/
example : withBound edge 2 = (2, [(0, 1)], 1, 2) := rfl

/-- With `L = 2` no cycle counts, so the empty edge set is a witness. -/
private theorem edge_feasible (L : ℕ) (hL : L ≤ 2) :
    PartialFeedbackEdgeSetFeasible (withBound edge L) :=
  ⟨∅, by simp, by simp, fun _ c hc hl => absurd (hc.three_le_length.trans (hl.trans hL))
    (by decide)⟩

/-- `fixedLDec 2` accepts the encoding of `edge`. -/
example : fixedLDec 2 (bitEncode edge) = true := by
  have hw : WellFormed (withBound edge 2) := by unfold WellFormed; decide
  simp [fixedLDec, bitDecode_bitEncode, hw, edge_feasible 2 le_rfl]

/-- `fixedLDec 3` rejects every graph with fewer than `3` vertices, here `edge`, although the
feasibility condition holds vacuously: well-formedness keeps `L ≤ n`. -/
example : PartialFeedbackEdgeSetFeasible (withBound edge 3) ∧
    fixedLDec 3 (bitEncode edge) = false := by
  have hw : ¬ WellFormed (withBound edge 3) := by unfold WellFormed; decide
  refine ⟨⟨{s(⟨0, by decide⟩, ⟨1, by decide⟩)}, fun e he => ?_, by simp, fun _ c hc _ => ?_⟩,
    by simp [fixedLDec, bitDecode_bitEncode, hw]⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he
    subst he
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · exfalso
    have h3 := hc.three_le_length
    have hp := hc.support_nodup
    have := (List.Nodup.length_le_card hp)
    simp at this
    omega

/-- A lone continuation bit is a truncated instance encoding. -/
example (L : ℕ) : fixedLDec L [true] = false := by
  have h : bitDecode (α := FixedLInstance) [true] = none := rfl
  simp [fixedLDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetFixedL
