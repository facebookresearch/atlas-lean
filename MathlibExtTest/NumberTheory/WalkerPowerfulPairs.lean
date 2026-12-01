/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.NumberTheory.WalkerPowerfulPairs

open MathlibExt.NumberTheory.WalkerPowerfulPairsWanted

-- Independently check both members of the seed pair: 12167 = 23³ and 12168 = 2³ * 3² * 13².
example : Nat.IsKFull 2 12167 ∧ Nat.IsKFull 2 (12167 + 1) ∧
    ¬ IsSquare (12167 : ℕ) ∧ ¬ IsSquare (12167 + 1 : ℕ) := by
  have hfac : (12167 : ℕ).primeFactors = {23} := by
    change (23 ^ 3 : ℕ).primeFactors = {23}
    exact Nat.primeFactors_prime_pow (by decide) (by decide)
  have hfac' : (12168 : ℕ).primeFactors = {2, 3, 13} := by
    change (2 ^ 3 * (3 ^ 2 * 13 ^ 2) : ℕ).primeFactors = {2, 3, 13}
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2),
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3),
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 13)]
    decide
  refine ⟨Nat.isKFull_two.mpr ⟨by decide, ?_⟩, Nat.isKFull_two.mpr ⟨by decide, ?_⟩,
    by norm_num, by norm_num⟩
  · intro p hp hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩
    rw [hfac, Finset.mem_singleton] at hm
    subst p
    decide
  · intro p hp hd
    have hm : p ∈ (12168 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩
    simp only [hfac', Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide

-- A client can ask for a consecutive powerful nonsquare pair beyond one million.
example : ∃ n : ℕ, 1000000 < n ∧ Nat.IsKFull 2 n ∧ Nat.IsKFull 2 (n + 1) ∧
    ¬ IsSquare n ∧ ¬ IsSquare (n + 1) := by
  obtain ⟨n, hn, hnot⟩ := infinite_consecutive_powerful_pairs_neither_square.exists_notMem_finset
    (Finset.range 1000001)
  rw [Finset.mem_range] at hnot
  exact ⟨n, by omega, hn⟩
