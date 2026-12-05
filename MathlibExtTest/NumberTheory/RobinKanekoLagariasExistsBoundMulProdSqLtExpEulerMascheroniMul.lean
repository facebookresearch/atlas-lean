/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMul
import MathlibExt.NumberTheory.HarmonicExtensionLogBound
import MathlibExt.NumberTheory.RobinAvoidedPrimeBounds

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMul

open Real MetaMathlibExt

-- `j = 1`: the omitted prime is `p₁ = 2`.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 2 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 1,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) - log 2) := by
  simpa only [Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat] using
    exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 1 le_rfl (by norm_num)

-- `j = 2`: the omitted prime is `p₂ = 3`.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 3 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 2,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) - log 3) := by
  simpa only [show 2 - 1 = 1 from rfl, Nat.nth_prime_one_eq_three, Nat.cast_ofNat] using
    exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 2 (by norm_num) (by norm_num)

-- `j = 3`: the omitted prime is `p₃ = 5`, the case with the smallest margin.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 5 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 3,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) - log 5) := by
  simpa only [show 3 - 1 = 2 from rfl, Nat.nth_prime_two_eq_five, Nat.cast_ofNat] using
    exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 3 (by norm_num) le_rfl

-- A single threshold works for all three omitted primes at once.
example : ∃ K : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) -
          log (Nat.nth Nat.Prime (j - 1))) := by
  obtain ⟨K₁, h₁⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 1 le_rfl (by norm_num)
  obtain ⟨K₂, h₂⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 2 (by norm_num)
    (by norm_num)
  obtain ⟨K₃, h₃⟩ := exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 3 (by norm_num) le_rfl
  refine ⟨max K₁ (max K₂ K₃), fun j hj hj3 k hk => ?_⟩
  interval_cases j
  · exact h₁ k (le_of_max_le_left hk)
  · exact h₂ k (le_of_max_le_left (le_of_max_le_right hk))
  · exact h₃ k (le_of_max_le_right (le_of_max_le_right hk))

end MathlibExtTest.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMul
