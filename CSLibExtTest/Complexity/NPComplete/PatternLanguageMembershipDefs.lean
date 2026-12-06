/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PatternLanguageMembershipDefs

namespace MetaMathlibExt.Complexity.NPComplete.PatternLanguageMembership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PatternLanguageMembershipInstance) :
    patternLanguageMembershipDec (bitEncode i) = true ↔
      WellFormed i ∧ PatternLanguageMembershipFeasible i := by
  simp [patternLanguageMembershipDec, bitDecode_bitEncode]

/-- The pattern `x x` with one variable `x` (name `0`), used twice. -/
private abbrev xx : List (Bool × ℕ) := [(true, 0), (true, 0)]

/-- The substitution `x ↦ 1 2` maps `x x` onto `1 2 1 2`. -/
example : patternLanguageMembershipDec
    (bitEncode ((xx, [1, 2, 1, 2]) : PatternLanguageMembershipInstance)) = true :=
  (dec_bitEncode _).2 ⟨List.cons_ne_nil _ _, fun _ => [1, 2], by simp, rfl⟩

/-- The image of `x x` is some word repeated twice, of even length, so it is never the word
`1 2 1` of length `3`. -/
example : patternLanguageMembershipDec
    (bitEncode ((xx, [1, 2, 1]) : PatternLanguageMembershipInstance)) = false := by
  have hf : ¬ PatternLanguageMembershipFeasible ((xx, [1, 2, 1]) :
      PatternLanguageMembershipInstance) := by
    rintro ⟨σ, -, h⟩
    have := congrArg List.length h
    simp [substitute] at this
    omega
  cases hd : patternLanguageMembershipDec
      (bitEncode ((xx, [1, 2, 1]) : PatternLanguageMembershipInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 hf

/-- Substitutions are nonerasing: `x 1` would match `1` only by erasing `x`. -/
example : ¬ PatternLanguageMembershipFeasible
    (([(true, 0), (false, 1)], [1]) : PatternLanguageMembershipInstance) := by
  rintro ⟨σ, hne, h⟩
  have h0 : σ 0 ≠ [] := hne (true, 0) (by simp) rfl
  simp [substitute] at h
  exact h0 h

/-- Terminals stand for themselves and each occurrence of a variable gets the same word:
`x 3 x` matches `5 3 5` but not `5 3 6`. -/
example : PatternLanguageMembershipFeasible
      (([(true, 0), (false, 3), (true, 0)], [5, 3, 5]) : PatternLanguageMembershipInstance) ∧
    ¬ PatternLanguageMembershipFeasible
      (([(true, 0), (false, 3), (true, 0)], [5, 3, 6]) : PatternLanguageMembershipInstance) := by
  refine ⟨⟨fun _ => [5], by simp, rfl⟩, ?_⟩
  rintro ⟨σ, -, h⟩
  simp [substitute] at h
  rcases hσ : σ 0 with _ | ⟨a, t⟩ <;> rw [hσ] at h
  · simp at h
  · have hl := congrArg List.length h
    simp at hl
    have ht : t = [] := List.length_eq_zero_iff.1 (by omega)
    subst ht
    simp at h
    omega

/-- Malformed: the empty pattern. It maps onto the empty word, so the feasibility predicate alone
accepts the instance; `WellFormed` rejects it. -/
example : PatternLanguageMembershipFeasible (([], []) : PatternLanguageMembershipInstance) ∧
    patternLanguageMembershipDec (bitEncode (([], []) : PatternLanguageMembershipInstance)) =
      false := by
  refine ⟨⟨fun _ => [], by simp, rfl⟩, ?_⟩
  cases hd : patternLanguageMembershipDec
      (bitEncode (([], []) : PatternLanguageMembershipInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1 (fun h => h rfl)

/-- A lone continuation bit is a truncated instance encoding. -/
example : patternLanguageMembershipDec [true] = false := by
  have h : bitDecode (α := PatternLanguageMembershipInstance) [true] = none := rfl
  simp [patternLanguageMembershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.PatternLanguageMembership
