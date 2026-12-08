/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StringToStringCorrectionDefs

namespace MetaMathlibExt.Complexity.NPComplete.StringToStringCorrection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StringToStringCorrectionInstance) :
    stringToStringCorrectionDec (bitEncode i) = true ↔
      WellFormed i ∧ StringToStringCorrectionFeasible i := by
  simp [stringToStringCorrectionDec, bitDecode_bitEncode]

/-- One interchange turns `0 1` into `1 0`. -/
example : stringToStringCorrectionDec
    (bitEncode ((2, [0, 1], [1, 0], 1) : StringToStringCorrectionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [[0, 1], [1, 0]], rfl, rfl, le_rfl,
    List.IsChain.cons_cons (Or.inr ⟨[], [], 0, 1, rfl, rfl⟩) (List.IsChain.singleton _)⟩

/-- Neither operation lengthens a string. -/
private theorem step_length {a b : List ℕ} (h : Step a b) : b.length ≤ a.length := by
  rcases h with ⟨l₁, l₂, c, rfl, rfl⟩ | ⟨l₁, l₂, c, d, rfl, rfl⟩ <;> simp

/-- With one operation `0` cannot become the longer `0 0`. -/
private theorem grow_infeasible : ¬ StringToStringCorrectionFeasible
    ((1, [0], [0, 0], 1) : StringToStringCorrectionInstance) := by
  rintro ⟨ws, hh, hl, hlen, hc⟩
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, ws⟩⟩⟩
  · simp at hh
  · simp at hh hl
    rw [← hh] at hl
    simp at hl
  · simp at hh hl
    subst hh hl
    have := step_length (List.isChain_pair.1 hc)
    simp at this
  · simp at hlen

/-- The decision problem rejects `0` to `0 0` within one operation, a well-formed instance. -/
example : stringToStringCorrectionDec
    (bitEncode ((1, [0], [0, 0], 1) : StringToStringCorrectionInstance)) = false := by
  cases hd : stringToStringCorrectionDec
      (bitEncode ((1, [0], [0, 0], 1) : StringToStringCorrectionInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 grow_infeasible

/-- The bound counts operations: `0 1 2` needs two deletions to become `1`, so bound `2` holds
with the chain `0 1 2`, `1 2`, `1`. -/
example : StringToStringCorrectionFeasible ((3, [0, 1, 2], [1], 2) :
    StringToStringCorrectionInstance) :=
  ⟨[[0, 1, 2], [1, 2], [1]], rfl, rfl, le_rfl,
    List.IsChain.cons_cons (Or.inl ⟨[], [1, 2], 0, rfl, rfl⟩)
      (List.IsChain.cons_cons (Or.inl ⟨[1], [], 2, rfl, rfl⟩) (List.IsChain.singleton _))⟩

/-- Malformed: the bound `0` with `x = y`. The one-entry chain works, so the feasibility
predicate alone accepts the instance; `WellFormed` requires `0 < K`. -/
example : StringToStringCorrectionFeasible ((1, [0], [0], 0) :
      StringToStringCorrectionInstance) ∧
    ¬ WellFormed ((1, [0], [0], 0) : StringToStringCorrectionInstance) :=
  ⟨⟨[[0]], rfl, rfl, le_rfl, List.IsChain.singleton _⟩, by unfold WellFormed; decide⟩

/-- Malformed: a symbol of `y` outside the alphabet. -/
example : ¬ WellFormed ((1, [0], [3], 1) : StringToStringCorrectionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : stringToStringCorrectionDec [true] = false := by
  have h : bitDecode (α := StringToStringCorrectionInstance) [true] = none := rfl
  simp [stringToStringCorrectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.StringToStringCorrection
