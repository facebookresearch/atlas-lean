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
private theorem tribonacci_three_through_five :
    (tribonacci 3, tribonacci 4, tribonacci 5) = (1, 2, 4) := by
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

-- A bound of 149 permits exponents 0 through 7, and a base at most 149
-- unless the exponent is zero. The list includes 1 via 2^0.
private def primePowersFor149 : List ℕ :=
  ((List.range 150).filter (fun p => decide p.Prime)).flatMap
    (fun p => (List.range 8).map (fun a => p ^ a))

private theorem prime_pow_mem_for149 {p a : ℕ} (hp : p.Prime) (h : p ^ a ≤ 149) :
    p ^ a ∈ primePowersFor149 := by
  by_cases ha : a = 0
  · rw [ha, pow_zero]
    decide
  have hp' : p < 150 := (Nat.le_self_pow ha p).trans_lt (Nat.lt_succ_of_le h)
  have ha' : a < 8 := by
    by_contra! h8
    have hlarge : 256 ≤ p ^ a :=
      (Nat.pow_le_pow_left hp.two_le 8).trans (Nat.pow_le_pow_right hp.pos h8)
    omega
  apply List.mem_flatMap.mpr
  exact ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hp', decide_eq_true hp⟩,
    List.mem_map.mpr ⟨a, List.mem_range.mpr ha', rfl⟩⟩

-- The next six terms are 7, 13, 24, 44, 81, 149. Check the last one
-- against all bounded prime powers, independently of the modular cover.
example : tribonacci 11 = 149 ∧ ¬ IsSumOfTwoPrimePowers (tribonacci 11 : ℤ) := by
  have h₃ : tribonacci 3 = 1 := congrArg Prod.fst tribonacci_three_through_five
  have h₄ : tribonacci 4 = 2 := congrArg (fun s => s.2.1) tribonacci_three_through_five
  have h₅ : tribonacci 5 = 4 := congrArg (fun s => s.2.2) tribonacci_three_through_five
  have h₁₁ : tribonacci 11 = 149 := by
    norm_num [tribonacci_add_three 8, tribonacci_add_three 7, tribonacci_add_three 6,
      tribonacci_add_three 5, tribonacci_add_three 4, tribonacci_add_three 3, h₃, h₄, h₅]
  refine ⟨h₁₁, ?_⟩
  rw [h₁₁, isSumOfTwoPrimePowers_natCast_iff]
  rintro ⟨p, q, a, b, hp, hq, he⟩
  have hno : ∀ x ∈ primePowersFor149, 149 - x ∉ primePowersFor149 := by decide +kernel
  have hdiff : 149 - p ^ a = q ^ b := by omega
  exact hno _ (prime_pow_mem_for149 hp (by omega))
    (hdiff ▸ prime_pow_mem_for149 hq (by omega))

example (cutoff : ℕ) : ∃ k, cutoff < k ∧ ¬ IsSumOfTwoPrimePowers (tribonacci k : ℤ) := by
  obtain ⟨k, hk, hbound⟩ :=
    tribonacci_infinite_not_isSumOfTwoPrimePowers.exists_notMem_finite (Set.finite_le_nat cutoff)
  exact ⟨k, Nat.lt_of_not_ge hbound, hk⟩
