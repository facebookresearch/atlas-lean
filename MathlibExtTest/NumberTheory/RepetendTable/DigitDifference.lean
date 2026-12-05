/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.DigitDifference
import Mathlib.Tactic.IntervalCases

/-! # Tests for differences of repetend digits -/

open MetaMathlibExt

-- Modulo 7, the rows indexed by the residues of 3² and 3 have bases 2 and 3.
-- Their digits at position 1 differ by −1.
example : (7 : ℤ) * (((2 ^ 2 / 7 % 2 : ℕ) : ℤ) - (3 ^ 2 / 7 % 3 : ℕ)) = -7 :=
  repetend_digit_sub_eq 7 3 1 2 1 1 (by decide) (by decide)

-- Modulo 1 every residue base is zero, even at exponent zero.
example (b y m d e : ℕ) :
    let r (x j : ℕ) := (b ^ x % 1) ^ (j + 1) / 1 % (b ^ x % 1)
    (r (y * m) e : ℤ) - r y d = 0 := by
  simpa only [Nat.mod_one, Int.natCast_one, Int.natCast_zero, Int.one_mul, Int.zero_mul,
    Int.sub_zero, Int.add_zero] using repetend_digit_sub_eq 1 b y m d e (by decide) (by simp)

private def scaledDigitDifference (n b d e : ℕ) : ℤ :=
  (n : ℤ) * (((b ^ (e + 1) / n % b : ℕ) : ℤ) - (b ^ (d + 1) / n % b : ℕ))

private def remainderDifference (n b d e : ℕ) : ℤ :=
  (b : ℤ) + (b ^ (d + 1) % n : ℕ) - (b ^ (e + 1) % n : ℕ)

-- For B = 3 and n = 7 the two signed choices exhaust the admissible pairs within
-- one period. Computing digits by division gives D = 7 in both cases. Computing
-- powers modulo 7 independently gives 3 + 6 − 2 and 3 + 5 − 1, respectively.
example : ∀ d e : Fin 6,
    (((d.val : ℤ) ≡ 2 [ZMOD 6] ∧ (e.val : ℤ) ≡ 1 [ZMOD 6]) ∨
      ((d.val : ℤ) ≡ -2 [ZMOD 6] ∧ (e.val : ℤ) ≡ -1 [ZMOD 6])) ↔
      (((d.val = 2 ∧ e.val = 1) ∨ (d.val = 4 ∧ e.val = 5)) ∧
        scaledDigitDifference 7 3 d.val e.val = 7 ∧ remainderDifference 7 3 d.val e.val = 7) := by
  decide

-- For n = 49 and Q = 7, the two pairs instead have equal digits, so D = 0.
-- The remainder expression gives 3 + 41 − 44 and 3 + 5 − 8, respectively.
example : scaledDigitDifference 49 3 14 7 = 0 ∧ remainderDifference 49 3 14 7 = 0 ∧
    scaledDigitDifference 49 3 28 35 = 0 ∧ remainderDifference 49 3 28 35 = 0 := by
  decide

-- A client with f = −1 reduces to the last two of the six residue classes.
example : scaledDigitDifference 7 3 4 5 = remainderDifference 7 3 4 5 ∧
    (scaledDigitDifference 7 3 4 5 = 0 ∨ scaledDigitDifference 7 3 4 5 = 7) := by
  have horder : orderOf (3 : ZMod 7) = 6 := by
    refine (orderOf_eq_iff (by decide : 0 < 6)).2 ⟨by decide, ?_⟩
    intro m hm hm₀
    interval_cases m <;> decide
  exact repetend_digit_sub_mem_zero_n 7 1 0 3 4 5 (-1) (by decide) (by decide)
    (by decide) horder (Or.inr rfl) (by decide) (by decide)
