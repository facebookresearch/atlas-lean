/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsDefs

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CircularConsecutiveSetsInstance) :
    circularConsecutiveSetsDec (bitEncode i) = true ↔ WellFormed i ∧ CircularConsecutiveSetsFeasible i := by
  simp [circularConsecutiveSetsDec, bitDecode_bitEncode]

/-- The set `{0, 1}` over a two-letter alphabet, with bound `2`. -/
private abbrev pair : CircularConsecutiveSetsInstance := (2, [[0, 1]], 2)

/-- The set `{0, 1}`, with bound `1`. -/
private abbrev short : CircularConsecutiveSetsInstance := (2, [[0, 1]], 1)

/-- The string `01` has the block `01`. -/
private theorem pair_feasible : CircularConsecutiveSetsFeasible pair :=
  ⟨[0, 1], le_rfl, by simp, fun S hS => by
    simp only [List.mem_singleton] at hS
    subst hS
    exact ⟨[0, 1], List.infix_append [] [0, 1] [0, 1], List.Perm.refl _⟩⟩

/-- With `|w| ≤ 1` no block of `ww` is a permutation of `{0, 1}`: such a block has two letters,
so it is all of `ww`, which repeats one letter. -/
private theorem short_not_feasible : ¬ CircularConsecutiveSetsFeasible short := by
  rintro ⟨w, hw, -, h⟩
  obtain ⟨b, hb, hperm⟩ := h [0, 1] (by simp)
  have hlen : b.length = 2 := by simpa using hperm.length_eq
  match w, hw with
  | [], _ => simpa [hlen] using hb.length_le
  | [x], _ =>
    have hbx : b = [x, x] := hb.eq_of_length (by simp [hlen])
    subst hbx
    exact absurd (hperm.nodup_iff.2 (by decide)) (by simp)

/-- The decision problem accepts `{0, 1}` with bound `2`. -/
example : circularConsecutiveSetsDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, pair_feasible⟩

/-- It rejects `{0, 1}` with bound `1`, a well-formed instance. -/
example : WellFormed short ∧ circularConsecutiveSetsDec (bitEncode short) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [circularConsecutiveSetsDec, bitDecode_bitEncode, short_not_feasible]⟩

/-- It rejects a malformed feasible instance: the subset `[0, 0]` repeats a symbol, the string
`00` still has a block that is its permutation, and only well formedness rejects it. -/
example : CircularConsecutiveSetsFeasible ((1, [[0, 0]], 2) : CircularConsecutiveSetsInstance) ∧
    circularConsecutiveSetsDec
      (bitEncode ((1, [[0, 0]], 2) : CircularConsecutiveSetsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0, 0]], 2) : CircularConsecutiveSetsInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨[0, 0], le_rfl, by simp, fun S hS => ?_⟩, by
    simp [circularConsecutiveSetsDec, bitDecode_bitEncode, hw]⟩
  simp only [List.mem_singleton] at hS
  subst hS
  exact ⟨[0, 0], List.infix_append [] [0, 0] [0, 0], List.Perm.refl _⟩

/-- Malformed: a symbol outside the alphabet. -/
example : ¬ WellFormed ((1, [[1]], 1) : CircularConsecutiveSetsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : circularConsecutiveSetsDec [true] = false := by
  have h : bitDecode (α := CircularConsecutiveSetsInstance) [true] = none := rfl
  simp [circularConsecutiveSetsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
