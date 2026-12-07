/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CarpentersRulerFoldingDefs

namespace MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CarpentersRulerFoldingInstance) :
    carpentersRulerFoldingDec (bitEncode i) = true ↔ WellFormed i ∧ RulerFoldingFeasible i := by
  simp [carpentersRulerFoldingDec, bitDecode_bitEncode]

/-- Joint `j` sits at the signed sum of the first `j` segments, starting from `0`. -/
example : jointPos [2, 3] [true, false] 0 = 0 ∧ jointPos [2, 3] [true, false] 1 = 2 ∧
    jointPos [2, 3] [true, false] 2 = -1 := by
  decide

/-- Folding two segments of length `2` back onto each other fits in length `2`. -/
private theorem twos_feasible : RulerFoldingFeasible ([2, 2], 2) :=
  ⟨[true, false], rfl, by decide⟩

/-- The decision problem accepts the ruler `2, 2` with case length `2`. -/
example : carpentersRulerFoldingDec (bitEncode (([2, 2], 2) : CarpentersRulerFoldingInstance)) =
    true := by
  have hw : WellFormed (([2, 2], 2) : CarpentersRulerFoldingInstance) := by
    unfold WellFormed; decide
  simp [carpentersRulerFoldingDec, bitDecode_bitEncode, hw, twos_feasible]

/-- Either direction of a segment of length `3` spans `3`, more than the case length `2`. -/
private theorem three_infeasible :
    ¬ RulerFoldingFeasible (([3], 2) : CarpentersRulerFoldingInstance) := by
  rintro ⟨dirs, hl, h⟩
  match dirs, hl with
  | [d], _ =>
    have key : ∀ d : Bool, ¬ ∀ j ≤ 1, ∀ j' ≤ 1, jointPos [3] [d] j - jointPos [3] [d] j' ≤ 2 := by
      decide
    exact key d h

/-- The decision problem rejects the well-formed segment `3` with case length `2`. -/
example : WellFormed (([3], 2) : CarpentersRulerFoldingInstance) ∧
    carpentersRulerFoldingDec (bitEncode (([3], 2) : CarpentersRulerFoldingInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [carpentersRulerFoldingDec, bitDecode_bitEncode, three_infeasible]

/-- A segment of length `0` folds into any case, so feasibility alone holds. -/
private theorem zero_feasible : RulerFoldingFeasible (([0], 1) : CarpentersRulerFoldingInstance) :=
  ⟨[true], rfl, by decide⟩

/-- Well-formedness requires positive lengths, so the decision problem rejects it. -/
example : ¬ WellFormed (([0], 1) : CarpentersRulerFoldingInstance) ∧
    carpentersRulerFoldingDec (bitEncode (([0], 1) : CarpentersRulerFoldingInstance)) = false := by
  have hw : ¬ WellFormed (([0], 1) : CarpentersRulerFoldingInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [carpentersRulerFoldingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an empty ruler, and the case length `0`. -/
example : ¬ WellFormed (([], 1) : CarpentersRulerFoldingInstance) ∧
    ¬ WellFormed (([1], 0) : CarpentersRulerFoldingInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : carpentersRulerFoldingDec [true] = false := by
  have h : bitDecode (α := CarpentersRulerFoldingInstance) [true] = none := rfl
  simp [carpentersRulerFoldingDec, h]

end MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding
