/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.ConditionalDiscrepancySigning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Two rows that rule out different bad sign words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.4.2, pp. 60–61, uses conditional expectation for MaxCut. These
matrix tests check the distinct simultaneous discrepancy result, not examples from the text.
-/

open ConditionalDiscrepancySigning Real Finset

private abbrev A : List (Bool → ℝ) := [1, 1, fun b => if b then -1 else 1]

-- The all-plus word is bad only in the false row. Flipping its last sign instead makes it bad
-- only in the true row. Controlling either row alone is not the simultaneous requirement.
example : finish A 0 ![true, true, true] false = 3 ∧ finish A 0 ![true, true, true] true = 1 ∧
    finish A 0 ![true, true, false] false = 1 ∧ finish A 0 ![true, true, false] true = 3 := by
  norm_num [A, finish, Fin.tail]

-- Both rows have energy 3, and sqrt(6 log 4) < 3. For this same returned word the two
-- discrepancies therefore both have magnitude exactly one; the first two signs must disagree.
example : let r := signing A (fun _ => 1 / 2)
    r 0 ≠ r 1 ∧ ∀ i, |finish A 0 r i| = 1 := by
  intro r
  have e (i : Bool) : energy A i = 3 := by cases i <;> norm_num [energy, A]
  have h (i : Bool) : |finish A 0 r i| < 3 := by
    have hb := equal_budgets A i
    rw [e] at hb
    have hl : log 4 < 3 / 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9]
    have hb' : |finish A 0 r i| ≤ sqrt (2 * 3 * log 4) := by
      simpa only [r, Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hb
    refine hb'.trans_lt ((sqrt_lt (by positivity) (by norm_num)).2 ?_)
    linarith
  let v (a b c i : Bool) : ℝ := (if a then 1 else -1) + (if b then 1 else -1) +
    (if c then (if i then -1 else 1) else -(if i then -1 else 1))
  have rows (s : Fin A.length → Bool) (i : Bool) : finish A 0 s i = v (s 0) (s 1) (s 2) i := by
    cases h₀ : s 0 <;> cases h₁ : s 1 <;> cases h₂ : s 2 <;> cases i <;>
      norm_num [v, A, finish, Fin.tail, h₀, h₁, h₂]
  have valid (a b c : Bool) : |v a b c false| < 3 → |v a b c true| < 3 →
      a ≠ b ∧ ∀ i, |v a b c i| = 1 := by
    cases a <;> cases b <;> cases c <;> norm_num [v, Bool.forall_bool]
  simp_rw [rows] at h ⊢; exact valid _ _ _ (h false) (h true)

-- A zero row needs no positive tilt or positive discrepancy allowance.
example (n : ℕ) (β : Bool → ℝ) (hp : ∀ i, 0 < β i) (hs : ∑ i, β i ≤ 1) :
    let Z := List.replicate n (0 : Bool → ℝ)
    finish Z 0 (signing Z β) true = 0 := by
  intro Z; have h := simultaneous Z β hp hs true
  simpa [energy, Z] using h
