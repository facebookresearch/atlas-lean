/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetDegreeThreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
  (FeedbackArcSetInstance FeedbackArcSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackArcSetInstance) :
    feedbackArcSetDegreeThreeDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackArcSetFeasible i := by
  simp [feedbackArcSetDegreeThreeDec, bitDecode_bitEncode]

/-- The ordering `0, 1` leaves no backward arc in `0 → 1`. -/
example :
    feedbackArcSetDegreeThreeDec (bitEncode ((2, [(0, 1)], 1) : FeedbackArcSetInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by unfold FeedbackArcSet.WellFormed; decide, fun v => ?_, by decide,
    by decide⟩, [0, 1], List.Perm.refl _, by decide⟩
  by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> simp_all [eq_comm]

/-- A vertex with four arcs exceeds the degree bound `3`, although the arcs form no cycle. -/
example :
    FeedbackArcSetFeasible ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1) : FeedbackArcSetInstance) ∧
      feedbackArcSetDegreeThreeDec
        (bitEncode ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1) : FeedbackArcSetInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1) : FeedbackArcSetInstance) :=
    fun h => absurd (h.2.1 0) (by decide)
  exact ⟨⟨[0, 1, 2, 3, 4], List.Perm.refl _, by decide⟩,
    by simp [feedbackArcSetDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- A bound above the number of arcs is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : FeedbackArcSetInstance) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackArcSetDegreeThreeDec [true] = false := by
  have h : bitDecode (α := FeedbackArcSetInstance) [true] = none := rfl
  simp [feedbackArcSetDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree
