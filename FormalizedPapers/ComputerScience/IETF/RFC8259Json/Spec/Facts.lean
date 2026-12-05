/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Parse

/-!
# Facts about the specification's reader used by the relations
-/

namespace Rfc8259Json.Spec

/-- Dropping a prefix twice drops it once. -/
theorem dropWhile_idem {α : Type} (p : α → Bool) (l : List α) : (l.dropWhile p).dropWhile p = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- Skipping whitespace twice skips it once. -/
theorem skipWs_skipWs (s : List Char) : skipWs (skipWs s) = skipWs s := dropWhile_idem _ _

/-- After skipping whitespace, the next character is not whitespace. -/
theorem skipWs_head (s : List Char) (c : Char) (h : (skipWs s).head? = some c) : isWs c = false := by
  unfold skipWs at h
  induction s with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : isWs a = true
    · simp [ha] at h; exact ih h
    · simp [ha] at h; subst h; simpa using ha

/-- An array body reads an array. -/
theorem arrayBody_arr (n : Nat) (s : List Char) (v : JValue) (r : List Char)
    (h : arrayBody n s = some (v, r)) : ∃ xs, v = .arr xs := by
  cases n with
  | zero => simp [arrayBody] at h
  | succ n =>
    simp only [arrayBody] at h
    split at h
    · simp at h; exact ⟨[], h.1.symm⟩
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp at h; exact ⟨_, h.1.symm⟩

/-- An object body reads an object. -/
theorem objectBody_obj (n : Nat) (s : List Char) (v : JValue) (r : List Char)
    (h : objectBody n s = some (v, r)) : ∃ ms, v = .obj ms := by
  cases n with
  | zero => simp [objectBody] at h
  | succ n =>
    simp only [objectBody] at h
    split at h
    · simp at h; exact ⟨[], h.1.symm⟩
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp at h; exact ⟨_, h.1.symm⟩

/-- A number token starts with `-` or a digit. -/
theorem scanNumber_head (s : List Char) (p : Num × List Char) (h : scanNumber s = some p) :
    ∀ c, s.head? = some c → c = '-' ∨ isDigit c = true := by
  intro c hc
  unfold scanNumber at h
  cases s with
  | nil => simp at hc
  | cons a l =>
    simp at hc; subst hc
    by_cases hm : a = '-'
    · exact Or.inl hm
    · right
      simp only [scanMinus, hm, ite_false] at h
      unfold scanInt at h
      by_cases h0 : a = '0'
      · subst h0; decide
      · simp only [h0, ite_false] at h
        by_cases hd : isDigit a = true
        · exact hd
        · simp [hd] at h

/-- A digit is not whitespace. -/
theorem isWs_of_isDigit (c : Char) (h : isDigit c = true) : isWs c = false := by
  unfold isWs
  by_cases h1 : c = ' '
  · subst h1; simp [isDigit] at h
  by_cases h2 : c = '\t'
  · subst h2; simp [isDigit] at h
  by_cases h3 : c = '\n'
  · subst h3; simp [isDigit] at h
  by_cases h4 : c = '\r'
  · subst h4; simp [isDigit] at h
  simp [h1, h2, h3, h4]

/-- A value starts with `{`, `[`, `"`, `t`, `f`, `n`, `-` or a digit: never
`]`, `}` or whitespace. -/
theorem value_head (n : Nat) (s : List Char) (p : JValue × List Char) (h : value n s = some p) :
    ∀ c, s.head? = some c → c ≠ ']' ∧ c ≠ '}' ∧ isWs c = false := by
  intro c hc
  cases n with
  | zero => simp [value] at h
  | succ n =>
    cases s with
    | nil => simp at hc
    | cons a l =>
      simp at hc; subst hc
      simp only [value] at h
      by_cases h1 : a = '{'
      · subst h1; decide
      by_cases h2 : a = '['
      · subst h2; decide
      by_cases h3 : a = '"'
      · subst h3; decide
      by_cases h4 : a = 't'
      · subst h4; decide
      by_cases h5 : a = 'f'
      · subst h5; decide
      by_cases h6 : a = 'n'
      · subst h6; decide
      simp only [h1, h2, h3, h4, h5, h6, ite_false] at h
      cases hn : scanNumber (a :: l) with
      | none => simp [hn] at h
      | some q =>
        rcases scanNumber_head _ q hn a rfl with hm | hd
        · subst hm; decide
        · refine ⟨?_, ?_, isWs_of_isDigit a hd⟩ <;> intro e <;> subst e <;> simp [isDigit] at hd

/-- A member starts with `"`. -/
theorem member_head (n : Nat) (s : List Char) (p : (List Char × JValue) × List Char) (h : member n s = some p) :
    ∀ c, s.head? = some c → c = '"' := by
  intro c hc
  cases n with
  | zero => simp [member] at h
  | succ n =>
    cases s with
    | nil => simp at hc
    | cons a l =>
      simp at hc; subst hc
      simp only [member] at h
      by_cases h1 : a = '"'
      · exact h1
      · simp [h1] at h

end Rfc8259Json.Spec
