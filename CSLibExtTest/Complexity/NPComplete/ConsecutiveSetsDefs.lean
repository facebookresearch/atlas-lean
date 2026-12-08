/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveSetsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : ConsecutiveSetsInstance) :
    consecutiveSetsDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsecutiveSetsFeasible i := by
  simp [consecutiveSetsDec, bitDecode_bitEncode]

/-- The set `{0, 1}` over a two-letter alphabet, with bound `2`. -/
private abbrev pair : ConsecutiveSetsInstance := (2, [[0, 1]], 2)

/-- The set `{0, 1}`, with bound `1`. -/
private abbrev short : ConsecutiveSetsInstance := (2, [[0, 1]], 1)

/-- The string `01` has the block `01`. -/
private theorem pair_feasible : ConsecutiveSetsFeasible pair :=
  ⟨[0, 1], le_rfl, by simp, fun S hS => by
    simp only [List.mem_singleton] at hS
    subst hS
    exact ⟨[0, 1], List.infix_refl _, List.Perm.refl _⟩⟩

/-- With `|w| ≤ 1` no block of `w` is a permutation of `{0, 1}`, which has two letters. -/
private theorem short_not_feasible : ¬ ConsecutiveSetsFeasible short := by
  rintro ⟨w, hw, -, h⟩
  obtain ⟨b, hb, hperm⟩ := h [0, 1] (by simp)
  have hlen : b.length = 2 := by simpa using hperm.length_eq
  have := hb.length_le
  change w.length ≤ 1 at hw
  omega

/-- The decision problem accepts `{0, 1}` with bound `2`. -/
example : consecutiveSetsDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, pair_feasible⟩

/-- It rejects `{0, 1}` with bound `1`, a well-formed instance. -/
example : WellFormed short ∧ consecutiveSetsDec (bitEncode short) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [consecutiveSetsDec, bitDecode_bitEncode, short_not_feasible]⟩

/-- It rejects a malformed feasible instance: the subset `[0, 0]` repeats a symbol, the string
`00` still has a block that is its permutation, and only well formedness rejects it. -/
example : ConsecutiveSetsFeasible ((1, [[0, 0]], 2) : ConsecutiveSetsInstance) ∧
    consecutiveSetsDec
      (bitEncode ((1, [[0, 0]], 2) : ConsecutiveSetsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0, 0]], 2) : ConsecutiveSetsInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨[0, 0], le_rfl, by simp, fun S hS => ?_⟩, by
    simp [consecutiveSetsDec, bitDecode_bitEncode, hw]⟩
  simp only [List.mem_singleton] at hS
  subst hS
  exact ⟨[0, 0], List.infix_refl _, List.Perm.refl _⟩

/-- Malformed: a symbol outside the alphabet. -/
example : ¬ WellFormed ((1, [[1]], 1) : ConsecutiveSetsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : consecutiveSetsDec [true] = false := by
  have h : bitDecode (α := ConsecutiveSetsInstance) [true] = none := rfl
  simp [consecutiveSetsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
