/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : LongestCommonSubsequenceInstance) :
    longestCommonSubsequenceDec (bitEncode i) = true ↔
      LongestCommonSubsequenceFeasible i := by
  simp [longestCommonSubsequenceDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := LongestCommonSubsequenceInstance

/-- `10` and `110` share the subsequence `10` of length `2`. -/
private abbrev yes : LongestCommonSubsequenceInstance := ([[true, false], [true, true, false]], 2)

/-- `1` and `0` share no letter, so no common subsequence has length `1`. -/
private abbrev no : LongestCommonSubsequenceInstance := ([[true], [false]], 1)

/-- The decision problem accepts `yes`, with the common subsequence `10`. -/
example : longestCommonSubsequenceDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨[true, false], le_rfl, by decide⟩

/-- A nonempty common subsequence of `1` and `0` would have a first letter in both. -/
private theorem no_infeasible : ¬ LongestCommonSubsequenceFeasible no := by
  rintro ⟨w, hlen, hsub⟩
  obtain ⟨b, rest, rfl⟩ : ∃ b rest, w = b :: rest := by
    cases w with
    | nil => simp at hlen
    | cons b rest => exact ⟨b, rest, rfl⟩
  have h1 := (hsub [true] (by simp)).subset (List.mem_cons_self ..)
  have h2 := (hsub [false] (by simp)).subset (List.mem_cons_self ..)
  simp only [List.mem_singleton] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- It rejects `no`. -/
example : longestCommonSubsequenceDec (bitEncode no) = false := by
  simp [longestCommonSubsequenceDec, bitDecode_bitEncode, no_infeasible]

/-- With no strings every word is a common subsequence, so any bound is met: the empty list with
bound `5` is accepted. -/
example : longestCommonSubsequenceDec (bitEncode (([], 5) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨List.replicate 5 true, by simp, by simp⟩

/-- The bound `0` is met by the empty word, even when the strings share no letter. -/
example : longestCommonSubsequenceDec (bitEncode (([[true], [false]], 0) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨[], le_rfl, by simp⟩

/-- There is no well-formedness condition: every decoded instance is decided by feasibility
alone, so a malformed instance does not exist; strings of different lengths are allowed. -/
example : longestCommonSubsequenceDec (bitEncode (([[true], [true, false, true]], 1) : Inst)) =
      true :=
  (dec_bitEncode _).2 ⟨[true], le_rfl, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestCommonSubsequenceDec [true] = false := by
  have h : bitDecode (α := LongestCommonSubsequenceInstance) [true] = none := rfl
  simp [longestCommonSubsequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
