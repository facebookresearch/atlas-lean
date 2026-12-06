/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularExpressionSubstitutionDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularExpressionSubstitution

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceBounded (parse ExprOver)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RegularExpressionSubstitutionInstance) :
    regularExpressionSubstitutionDec (bitEncode i) = true ↔ WellFormed i ∧ RegularExpressionSubstitutionFeasible i := by
  simp [regularExpressionSubstitutionDec, bitDecode_bitEncode]

/-- `substitute` replaces each variable `m + k` by the `k`-th word and keeps the letters below
`m`; a variable without a word becomes empty. -/
example : substitute 1 [[0, 0]] [0, 1, 0] = [0, 0, 0, 0] ∧ substitute 1 [] [1] = [] := by decide

/-- The variable `1` with the expression `0` for it yields the target `0`. -/
example :
    regularExpressionSubstitutionDec
        (bitEncode ((1, [(2, 1)], [[(2, 0)]], [0]) : RegularExpressionSubstitutionInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨⟨⟨.char 1, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    by simp only [List.mem_singleton, forall_eq]
       exact ⟨.char 0, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    by simp⟩,
    .char 1, rfl, [1], by simp, [[0]], .cons ⟨.char 0, rfl, by simp⟩ .nil, by decide⟩

/-- The variable `1` with the expression `0` for it yields only the word `0`, not `0 0`. -/
example :
    WellFormed ((1, [(2, 1)], [[(2, 0)]], [0, 0]) : RegularExpressionSubstitutionInstance) ∧
      regularExpressionSubstitutionDec
        (bitEncode ((1, [(2, 1)], [[(2, 0)]], [0, 0]) : RegularExpressionSubstitutionInstance)) =
        false := by
  have hf : ¬ RegularExpressionSubstitutionFeasible
      ((1, [(2, 1)], [[(2, 0)]], [0, 0]) : RegularExpressionSubstitutionInstance) := by
    rintro ⟨R, hR, z, hz, ws, hws, hsub⟩
    have hp : parse [(2, 1)] = some (.char 1) := rfl
    rw [hp] at hR
    cases hR
    simp only [RegularExpression.matches'_char] at hz
    subst hz
    obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches' ∧
        ws = [w] := by
      rcases hws with _ | ⟨⟨E, hE, hwE⟩, hrest⟩
      cases hrest
      have hp0 : parse [(2, 0)] = some (.char 0) := rfl
      rw [hp0] at hE
      cases hE
      exact ⟨_, hwE, rfl⟩
    simp only [RegularExpression.matches'_char] at hw
    subst hw
    exact absurd hsub (by decide)
  exact ⟨⟨⟨.char 1, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    by simp only [List.mem_singleton, forall_eq]
       exact ⟨.char 0, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    by simp⟩, by simp [regularExpressionSubstitutionDec, bitDecode_bitEncode, hf]⟩

/-- A letter outside the alphabet in an expression and in the target is malformed, although the
substitution produces the target. -/
example :
    RegularExpressionSubstitutionFeasible
        ((1, [(2, 1)], [[(2, 3)]], [3]) : RegularExpressionSubstitutionInstance) ∧
      regularExpressionSubstitutionDec
        (bitEncode ((1, [(2, 1)], [[(2, 3)]], [3]) : RegularExpressionSubstitutionInstance)) =
        false := by
  have hw : ¬ WellFormed ((1, [(2, 1)], [[(2, 3)]], [3]) : RegularExpressionSubstitutionInstance) :=
    fun h => absurd (h.2.2 3 (by simp)) (by decide)
  exact ⟨⟨.char 1, rfl, [1], by simp, [[3]], .cons ⟨.char 3, rfl, by simp⟩ .nil, by decide⟩,
    by simp [regularExpressionSubstitutionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : regularExpressionSubstitutionDec [true] = false := by
  have h : bitDecode (α := RegularExpressionSubstitutionInstance) [true] = none := rfl
  simp [regularExpressionSubstitutionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularExpressionSubstitution
