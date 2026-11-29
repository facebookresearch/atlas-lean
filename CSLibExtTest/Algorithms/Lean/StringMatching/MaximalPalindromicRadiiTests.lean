/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.MaximalPalindromicRadii
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for maximal palindromic radii and longest-factor recovery -/

open Cslib.Algorithms.Lean.StringMatching

-- The independent check uses endpoint bounds and the equality with reversal, not the radius code.
private def admissible {α : Type*} (w : List α) (c k : Nat) : Prop :=
  let p := ((w.drop (c / 2 - k)).take (((c + 1) / 2 + k) - (c / 2 - k)))
  k ≤ c / 2 ∧ (c + 1) / 2 + k ≤ w.length ∧ p.reverse = p

private instance {α : Type*} [DecidableEq α] (w : List α) (c k : Nat) :
    Decidable (admissible w c k) := by
  unfold admissible
  infer_instance

private theorem radius_eq_checked {α : Type*} (w : List α) (c : Fin (2 * w.length + 1)) (r : Nat)
    (hr : admissible w c.val r)
    (hmax : ∀ k : Fin (c.val / 2 + 1), admissible w c.val k.val → k.val ≤ r) :
    maximalPalindromicRadius w c = r := by
  have hiff (k : Nat) : admissible w c.val k ↔ k ≤ c.val / 2 ∧
      (c.val + 1) / 2 + k ≤ w.length ∧ ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).Palindrome := by
    simp only [admissible, List.Palindrome.iff_reverse_eq]
    have hlen (hl : k ≤ c.val / 2) :
        (c.val + 1) / 2 + k - (c.val / 2 - k) = 2 * k + c.val % 2 := by omega
    constructor <;> rintro ⟨hl, hu, hp⟩ <;> exact ⟨hl, hu, by simpa only [hlen hl] using hp⟩
  apply (isGreatest_maximalPalindromicRadius w c).unique
  refine ⟨(hiff r).mp hr, ?_⟩
  intro k hk
  exact hmax ⟨k, Nat.lt_succ_of_le hk.1⟩ ((hiff k).mpr hk)

-- An empty word has just one gap. A singleton has two gaps and one letter, all radius zero.
example (c : Fin (2 * ([] : List Nat).length + 1)) : maximalPalindromicRadius [] c = 0 := by
  fin_cases c
  exact radius_eq_checked _ _ _ (by decide) (by decide)

example (c : Fin (2 * ([7] : List Nat).length + 1)) : maximalPalindromicRadius [7] c = 0 := by
  fin_cases c <;> exact radius_eq_checked _ _ _ (by decide) (by decide)

-- In `aba`, the central letter has radius one, while both adjacent gaps have radius zero.
private def aba : List (Fin 3) := [0, 1, 0]

private theorem aba_radii (c : Fin (2 * aba.length + 1)) :
    maximalPalindromicRadius aba c = if c.val = 3 then 1 else 0 := by
  fin_cases c <;> exact radius_eq_checked _ _ _ (by decide) (by decide)

-- Exercise the ternary characterization through its public statement.
example : MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome aba := by
  have h := (isGreatest_maximalPalindromicRadius_ternary aba 3).1
  rw [aba_radii] at h
  exact h.2.2

-- In `cabba`, the gap before the second `b` has radius two. All other radii are zero.
private def cabba : List Nat := [2, 0, 1, 1, 0]

example (c : Fin (2 * cabba.length + 1)) :
    maximalPalindromicRadius cabba c = if c.val = 6 then 2 else 0 := by
  fin_cases c <;> exact radius_eq_checked _ _ _ (by decide) (by decide)

-- In `aaba`, `aa` and `aba` tie on radius, but `aba` is longer. Check all endpoint pairs
-- independently: the occurrence at `[1, 4)` is palindromic, and none has length greater than three.
private def aaba : List Nat := [1, 1, 0, 1]

example : ((aaba.drop 1).take 3).Palindrome ∧
    ∀ l r : Fin (aaba.length + 1), ((aaba.drop l.val).take (r.val - l.val)).Palindrome →
      r.val - l.val ≤ 3 := by
  decide

private theorem aaba_radii (c : Fin (2 * aaba.length + 1)) :
    maximalPalindromicRadius aaba c = if c.val = 2 ∨ c.val = 5 then 1 else 0 := by
  fin_cases c <;> exact radius_eq_checked _ _ _ (by decide) (by decide)

-- The palindrome occurrence `[1, 4)` is assigned to center `1 + 4` with radius `(4 - 1) / 2`.
example : 1 ≤ maximalPalindromicRadius aaba 5 := by
  obtain ⟨c, hc, hk, _, _⟩ := palindromic_factor_radius aaba (l := 1) (r := 4)
    (by decide) (by decide) (by decide)
  have hc' : c = 5 := Fin.ext hc
  simpa only [hc'] using hk

-- A client that selects the longer of the two equal-radius candidates recovers the actual infix.
example : ([1, 0, 1] : List Nat).Palindrome ∧ ([1, 0, 1] : List Nat).IsInfix aaba ∧
    ∀ u : List Nat, u.IsInfix aaba → u.Palindrome → u.length ≤ 3 := by
  have hmax (c : Fin (2 * aaba.length + 1)) :
      2 * maximalPalindromicRadius aaba c + c.val % 2 ≤
        2 * maximalPalindromicRadius aaba 5 + (5 : Fin (2 * aaba.length + 1)).val % 2 := by
    rw [aaba_radii c, aaba_radii 5]
    fin_cases c <;> decide
  have h := longest_palindromic_factor_of_maximal_center aaba 5 hmax
  dsimp only at h
  rw [aaba_radii 5] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩
