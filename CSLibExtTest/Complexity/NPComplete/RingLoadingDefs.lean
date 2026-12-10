/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RingLoadingDefs

namespace MetaMathlibExt.Complexity.NPComplete.RingLoading

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RingLoadingInstance) :
    ringLoadingDec (bitEncode i) = true ↔ WellFormed i ∧ RingLoadingFeasible i := by
  simp [ringLoadingDec, bitDecode_bitEncode]

/-- `demand` reads the upper triangle row by row and defaults to `0`. -/
example : demand ([[1, 2], [3], []], 1) 0 2 = 2 ∧ demand ([[1, 2], [3], []], 1) 1 2 = 3 ∧
    demand ([[1, 2], [3], []], 1) 0 5 = 0 := by decide

/-- One demand of `1` routed clockwise loads the links by at most `1`. -/
example : ringLoadingDec (bitEncode (([[1], []], 1) : RingLoadingInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ _ => true, by decide⟩

/-- A demand of `2` loads some link by `2` whichever way it is routed. -/
example :
    WellFormed (([[2], []], 1) : RingLoadingInstance) ∧
      ringLoadingDec (bitEncode (([[2], []], 1) : RingLoadingInstance)) = false := by
  have hf : ¬ RingLoadingFeasible (([[2], []], 1) : RingLoadingInstance) := by
    unfold RingLoadingFeasible; decide
  exact ⟨by unfold WellFormed; decide, by simp [ringLoadingDec, bitDecode_bitEncode, hf]⟩

/-- The bound `0` is malformed, although no demand loads any link. -/
example :
    RingLoadingFeasible (([[0], []], 0) : RingLoadingInstance) ∧
      ringLoadingDec (bitEncode (([[0], []], 0) : RingLoadingInstance)) = false := by
  have hw : ¬ WellFormed (([[0], []], 0) : RingLoadingInstance) := by unfold WellFormed; decide
  exact ⟨⟨fun _ _ => true, by decide⟩, by simp [ringLoadingDec, bitDecode_bitEncode, hw]⟩

/-- A row of the wrong length is malformed. -/
example : ¬ WellFormed (([[1, 1], []], 1) : RingLoadingInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : ringLoadingDec [true] = false := by
  have h : bitDecode (α := RingLoadingInstance) [true] = none := rfl
  simp [ringLoadingDec, h]

end MetaMathlibExt.Complexity.NPComplete.RingLoading
