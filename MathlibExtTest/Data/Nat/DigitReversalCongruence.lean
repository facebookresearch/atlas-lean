/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Data.Nat.DigitReversalCongruence

/-! # Positional reversal, fixed width and non-involutive bases -/

-- A zero at one end does not change membership even though reversing changes the value.
example : let w := [false, true, true, false, false]
    Nat.ofBitsBE w = 12 ∧ Nat.ofBitsBE w.reverse = 6 := by decide

example : 3 ∣ Nat.ofBitsBE ([] : List Bool).reverse := by decide

-- Two is neither 1 nor -1 modulo 15, while four is an involution other than ±1.
example (w : List ℕ) : 15 ∣ Nat.ofDigits 4 w.reverse ↔ 15 ∣ Nat.ofDigits 4 w :=
  Nat.dvd_ofDigits_reverse_iff_of_sq_modEq_one (by decide) w

example : ¬ (∀ w : List ℕ, (∀ d ∈ w, d < 2) →
    Nat.ofDigits 2 w.reverse ≡ 2 ^ (w.length - 1) * Nat.ofDigits 2 w [MOD 5]) := by
  rw [Nat.ofDigits_reverse_modEq_iff 2 5 (by decide)]
  decide

-- Thirteen divides its own four-bit spelling, but not its reversal, eleven.
example : 13 ∣ Nat.ofBitsBE [true, true, false, true] ∧
    ¬13 ∣ Nat.ofBitsBE [true, true, false, true].reverse := by decide

#print axioms Nat.three_dvd_ofBitsBE_reverse_iff
#print axioms Nat.ofDigits_reverse_modEq_iff
