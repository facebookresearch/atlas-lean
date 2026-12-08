/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : ShortestCommonSupersequenceInstance) :
    shortestCommonSupersequenceDec (bitEncode i) = true ↔
      ShortestCommonSupersequenceFeasible i := by
  simp [shortestCommonSupersequenceDec, bitDecode_bitEncode]

/-- `[true, false]` has both `[true]` and `[false]` as subsequences. -/
example : shortestCommonSupersequenceDec
    (bitEncode (([[true], [false]], 2) : ShortestCommonSupersequenceInstance)) = true :=
  (dec_bitEncode _).2 ⟨[true, false], le_rfl, by decide⟩

/-- A supersequence of `[true]` and `[false]` contains both letters, so it has length at least
`2`: bound `1` fails. -/
private theorem one_infeasible : ¬ ShortestCommonSupersequenceFeasible
    (([[true], [false]], 1) : ShortestCommonSupersequenceInstance) := by
  rintro ⟨w, hlen, hsub⟩
  have ht : true ∈ w := (hsub [true] (by simp)).subset (by simp)
  have hf : false ∈ w := (hsub [false] (by simp)).subset (by simp)
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp at ht
  · simp at ht hf
    exact absurd (ht.symm.trans hf) (by decide)
  · simp at hlen

/-- The decision problem rejects the bound `1`. -/
example : shortestCommonSupersequenceDec
    (bitEncode (([[true], [false]], 1) : ShortestCommonSupersequenceInstance)) = false := by
  cases hd : shortestCommonSupersequenceDec
      (bitEncode (([[true], [false]], 1) : ShortestCommonSupersequenceInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd) one_infeasible

/-- Subsequences need not be contiguous: `[true, true]` fits into `[true, false, true]` with
the `false` between its letters. -/
example : ShortestCommonSupersequenceFeasible
    (([[true, true], [false]], 3) : ShortestCommonSupersequenceInstance) :=
  ⟨[true, false, true], le_rfl, by decide⟩

/-- Every decoded pair is an instance: with no strings the empty word is a supersequence of
length `0`. -/
example : shortestCommonSupersequenceDec
    (bitEncode (([], 0) : ShortestCommonSupersequenceInstance)) = true :=
  (dec_bitEncode _).2 ⟨[], le_rfl, by simp⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestCommonSupersequenceDec [true] = false := by
  have h : bitDecode (α := ShortestCommonSupersequenceInstance) [true] = none := rfl
  simp [shortestCommonSupersequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
