/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.CommaNotReachShift

open MetaMathlibExt Relation

private theorem eq_of_terminal_reachable {c n t : ℕ} (h : ∀ m, ¬ IsCommaSucc c n m)
    (ht : ReflTransGen (IsCommaSucc c) n t) : t = n := by
  rcases ht.cases_head with hnt | ⟨m, hm, _⟩
  · exact hnt.symm
  · exact (h m hm).elim

-- `(1, 1)₃ = 22` and its shift `(2, 1)₄ = 57` are both terminal.
private theorem terminal22 (m : ℕ) : ¬ IsCommaSucc 3 22 m := by
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  norm_num
  omega

private theorem terminal57 (m : ℕ) : ¬ IsCommaSucc 4 57 m := by
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  norm_num
  omega

example : (∀ t, ReflTransGen (IsCommaSucc 3) 22 t → t < 27) ∧
    (∀ t, ReflTransGen (IsCommaSucc 4) 57 t → t < 64) := by
  constructor <;> intro t ht
  · rw [eq_of_terminal_reachable terminal22 ht]; decide
  · rw [eq_of_terminal_reachable terminal57 ht]; decide

-- Different admissible digit pairs give distinct shifted numerals in base four.
example (r s r' s' : ℕ) (hs : s < 3) (hs' : s' < 3)
    (h : 48 + (r + 1) * 4 + s = 48 + (r' + 1) * 4 + s') : r = r' ∧ s = s' := by
  omega

private theorem exit20 : IsCommaSucc 3 20 27 := by
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  decide

-- A last digit of zero leads to the maximal digit and then to an exit.
example : ReflTransGen (IsCommaSucc 3) 18 27 := by
  apply ReflTransGen.head _ (ReflTransGen.single exit20)
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  decide

-- The exceptional base-four terminal 54 would have to come from 20, which exits.
example : (∀ t, ReflTransGen (IsCommaSucc 4) 54 t → t < 64) ∧
    ¬ ∃ r s, r < 3 ∧ s < 3 ∧ 54 = 48 + (r + 1) * 4 + s ∧
      ∀ t, ReflTransGen (IsCommaSucc 3) (18 + r * 3 + s) t → t < 27 := by
  constructor
  · have hterm (m : ℕ) : ¬ IsCommaSucc 4 54 m := by
      rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
      norm_num
      omega
    intro t ht
    rw [eq_of_terminal_reachable hterm ht]
    decide
  · rintro ⟨r, s, _, hs, heq, hstay⟩
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 2 := by omega
    exact (Nat.lt_irrefl 27) (hstay 27 (ReflTransGen.single exit20))

private theorem successor102 (m : ℕ) : IsCommaSucc 5 102 m ↔ m = 116 := by
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  norm_num
  omega

-- Shifting `(0, 2)₅` to `(1, 2)₆` preserves the internal step to `(3, 1)₅` and `(4, 1)₆`.
example : IsCommaSucc 5 102 116 ∧ IsCommaSucc 6 188 205 := by
  refine ⟨(successor102 116).2 rfl, ?_⟩
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  decide

-- A row-zero leftover in base five. Its path makes an internal step to the terminal 116.
example : (∀ t, ReflTransGen (IsCommaSucc 5) 102 t → t < 125) ∧
    ¬ ∃ r s : ℕ, 102 = 100 + (r + 1) * 5 + s := by
  constructor
  · have hterm (m : ℕ) : ¬ IsCommaSucc 5 116 m := by
      rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
      norm_num
      omega
    intro t ht
    rcases ht.cases_head with rfl | ⟨m, hm, hmt⟩
    · decide
    · obtain rfl := (successor102 m).1 hm
      rw [eq_of_terminal_reachable hterm hmt]
      decide
  · rintro ⟨r, s, heq⟩
    omega

-- Client check: the public shift theorem gives the non-escape of 57 from that of 22.
example : ∀ t, ReflTransGen (IsCommaSucc 4) 57 t → t < 64 := by
  have h := (commaNotReach_shift_injection 4 3 (by decide) (by decide)).1 1 1
    (by decide) (by decide) ⟨by decide, by decide, fun t ht => by
      rw [eq_of_terminal_reachable terminal22 ht]
      decide⟩
  exact h.2.2

-- Lemma 14's decimal example: 921 leads to 940, and the shifted pair is 1244, 1265 in base 11.
example : IsCommaSucc 11 1244 1265 := by
  apply (commaSucc_overline_iff 11 3 2 1 4 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  decide

-- Use the reverse implication on the smallest base pair admitting an internal step.
example : IsCommaSucc 3 19 24 := by
  apply (commaSucc_overline_iff 4 3 0 1 2 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr
  rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
  decide

-- At b = k = 3, the base-two successor is the boundary 8; its shifted source 22 is terminal.
example : IsCommaSucc 2 5 8 ∧ ¬ IsCommaSucc 2 5 6 ∧ ¬ IsCommaSucc 3 22 24 := by
  refine ⟨?_, ?_, terminal22 24⟩
  · rw [isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)]
    decide
  · exact fun h => terminal22 24 ((commaSucc_overline_iff 3 3 0 1 1 0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).mp h)

-- With last digit zero the two internal candidates use different last digits.
example : IsCommaSucc 2 4 5 ∧ ¬ IsCommaSucc 3 21 22 := by
  unfold IsCommaSucc IsCommaCandidate commaMsd
  decide

-- The digit-length restriction matters: the asserted equivalence fails for k = 2.
example : IsCommaSucc 3 1 5 ∧ ¬ IsCommaSucc 4 5 10 := by
  unfold IsCommaSucc IsCommaCandidate commaMsd
  decide
