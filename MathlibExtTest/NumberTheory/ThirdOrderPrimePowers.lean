/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThirdOrderPrimePowers
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- Zero exponents allow the least possible sum, even with equal prime bases.
example : IsSumOfTwoPrimePowers 2 := isSumOfTwoPrimePowers_two

example : ¬ IsSumOfTwoPrimePowers 1 := not_isSumOfTwoPrimePowers_of_lt_two (by decide)

-- Both summands may also be proper powers of distinct primes.
example : IsSumOfTwoPrimePowers 17 :=
  (isSumOfTwoPrimePowers_natCast_iff 17).mpr
    ⟨2, 3, 3, 2, Nat.prime_two, Nat.prime_three, by norm_num⟩

-- Exceptional terms cannot all be explained by repeated visits to a single value.
example : ∃ s : ℕ → ℕ, ∀ m, ∃ k, ¬ IsSumOfTwoPrimePowers (s k : ℤ) ∧ s k ≠ m := by
  obtain ⟨s, _, hf, _, _, hi⟩ := infinite_thirdOrderRecurrence_with_infinite_not_isSum.nonempty
  exact ⟨s, fun m => hi.exists_notMem_finite (hf m)⟩

-- Starting from (0,0,1), three steps give (1,2,4).
example : (tribonacci 3, tribonacci 4, tribonacci 5) = (1, 2, 4) := by
  have h₀ : tribonacci 0 = 0 := congrArg Prod.fst tribonacci_initial
  have h₁ : tribonacci 1 = 0 := congrArg (fun s => s.2.1) tribonacci_initial
  have h₂ : tribonacci 2 = 1 := congrArg (fun s => s.2.2) tribonacci_initial
  have h₃ : tribonacci 3 = 1 := by rw [tribonacci_add_three 0, h₀, h₁, h₂]
  have h₄ : tribonacci 4 = 2 := by rw [tribonacci_add_three 1, h₁, h₂, h₃]
  have h₅ : tribonacci 5 = 4 := by rw [tribonacci_add_three 2, h₂, h₃, h₄]
  rw [h₃, h₄, h₅]

-- At exponent 9, the residue modulo 3 forces the other base to be 3.
-- Its full cycle of powers modulo 41 misses the required residue 28 - 2^9.
example : 2 ^ 9 % 3 = (2 : ℕ) ∧ 3 ^ 8 % 41 = (1 : ℕ) ∧
    ∀ j : Fin 8, (2 ^ 9 + 3 ^ j.val) % 41 ≠ (28 : ℕ) := by decide

-- At exponent 4, the residue modulo 7 forces base 7, excluded modulo 85.
example : 2 ^ 4 % 7 = (2 : ℕ) ∧ 7 ^ 16 % 85 = (1 : ℕ) ∧
    ∀ j : Fin 16, (2 ^ 4 + 7 ^ j.val) % 85 ≠ (69 : ℕ) := by decide

example (cutoff : ℕ) : ∃ k, cutoff < k ∧ ¬ IsSumOfTwoPrimePowers (tribonacci k : ℤ) := by
  obtain ⟨k, hk, hbound⟩ :=
    tribonacci_infinite_not_isSumOfTwoPrimePowers.exists_notMem_finite (Set.finite_le_nat cutoff)
  exact ⟨k, Nat.lt_of_not_ge hbound, hk⟩
