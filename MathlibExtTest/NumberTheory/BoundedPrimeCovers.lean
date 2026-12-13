/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedPrimeCovers
import Mathlib.Data.ZMod.Basic

-- A genuine minus cover, including the negative term 4 − 7 in the second sequence.
example (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 7 ∧ (p : ℤ) ∣ (4 : ℤ) ^ n - 7 := by
  have h := Nat.bounded_prime_cover_mul_pow_iff (a := 4) (b := 7) (by decide) (by decide)
    (by decide) 1 (Or.inl rfl)
  have H := h.mp (fun m _ ↦ ⟨3, Nat.prime_three, by decide, by decide, by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    push_cast; rw [show (4 : ZMod 3) = 1 by decide, one_pow]; decide⟩) n hn
  simpa using H

-- The plus-sign case allows five as the coefficient; here 3 divides 5·4^m+1 for every m.
example (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 5 ∧ (p : ℤ) ∣ (4 : ℤ) ^ n + 5 := by
  have h := Nat.bounded_prime_cover_mul_pow_iff (a := 4) (b := 5) (by decide) (by decide)
    (by decide) (-1) (Or.inr rfl)
  have H := h.mp (fun m _ ↦ ⟨3, Nat.prime_three, by decide, by decide, by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    push_cast; rw [show (4 : ZMod 3) = 1 by decide, one_pow]; decide⟩) n hn
  simpa using H
