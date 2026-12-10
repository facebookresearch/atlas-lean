/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog

open Real MetaMathlibExt

-- `j = 1`: the omitted prime is `p₁ = 2`.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 2 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 1,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant * log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / 2)) := by
  obtain ⟨K, hK⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 1 le_rfl
    (by norm_num)
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat] at h
  exact h

-- `j = 2`: the omitted prime is `p₂ = 3`.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 3 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 2,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant * log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / 3)) := by
  obtain ⟨K, hK⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 2
    (by norm_num) (by norm_num)
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  simp only [Nat.reduceSub, Nat.nth_prime_one_eq_three, Nat.cast_ofNat] at h
  exact h

-- `j = 3`: the omitted prime is `p₃ = 5`.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 5 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 3,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant * log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / 5)) := by
  obtain ⟨K, hK⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 3
    (by norm_num) le_rfl
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  simp only [Nat.reduceSub, Nat.nth_prime_two_eq_five, Nat.cast_ofNat] at h
  exact h

-- One threshold serves all three omitted primes at once.
example : ∃ K : ℕ, ∀ j ∈ Finset.Icc 1 3, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / Nat.nth Nat.Prime (j - 1))) := by
  obtain ⟨K₁, h₁⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 1 le_rfl
    (by norm_num)
  obtain ⟨K₂, h₂⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 2
    (by norm_num) (by norm_num)
  obtain ⟨K₃, h₃⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log 3
    (by norm_num) le_rfl
  refine ⟨max K₁ (max K₂ K₃), fun j hj k hk => ?_⟩
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by
    rw [Finset.mem_Icc] at hj
    omega
  rcases hj' with rfl | rfl | rfl
  · exact h₁ k (le_trans (le_max_left _ _) hk)
  · exact h₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  · exact h₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)

end MathlibExtTest.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog
