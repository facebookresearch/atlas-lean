/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClosestStringDefs

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ClosestStringInstance) :
    closestStringDec (bitEncode i) = true ↔ WellFormed i ∧ ClosestStringFeasible i := by
  simp [closestStringDec, bitDecode_bitEncode]

/-- Two equal strings `1`, with bound `0`. -/
private abbrev equal : ClosestStringInstance := ([[true], [true]], 0)

/-- The strings `1` and `0`, with bound `0`. -/
private abbrev differ : ClosestStringInstance := ([[true], [false]], 0)

/-- No one-letter center agrees with both `1` and `0`. -/
private theorem differ_not_feasible : ¬ ClosestStringFeasible differ := by
  rintro ⟨c, hlen, h⟩
  match c, hlen with
  | [b], _ =>
    have h1 := h [true] (by simp)
    have h2 := h [false] (by simp)
    cases b <;> simp at h1 h2

/-- The decision problem accepts two equal strings with bound `0`. -/
example : closestStringDec (bitEncode equal) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [true], rfl, by simp⟩

/-- It rejects `1` and `0` with bound `0`, a well-formed instance. -/
example : WellFormed differ ∧ closestStringDec (bitEncode differ) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [closestStringDec, bitDecode_bitEncode, differ_not_feasible]⟩

/-- Mismatches are counted over `List.zip`, which truncates: the center `1` has no mismatch with
`10`, so strings of different lengths are feasible, and only well formedness rejects them. -/
example : ClosestStringFeasible ([[true], [true, false]], 0) ∧
    closestStringDec (bitEncode (([[true], [true, false]], 0) : ClosestStringInstance)) =
      false := by
  have hw : ¬ WellFormed (([[true], [true, false]], 0) : ClosestStringInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[true], rfl, by simp⟩, by simp [closestStringDec, bitDecode_bitEncode, hw]⟩

/-- The center takes the length of the first string; with no strings it is empty. -/
example : ClosestStringFeasible (([], 0) : ClosestStringInstance) := ⟨[], rfl, by simp⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : closestStringDec [true] = false := by
  have h : bitDecode (α := ClosestStringInstance) [true] = none := rfl
  simp [closestStringDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClosestString
