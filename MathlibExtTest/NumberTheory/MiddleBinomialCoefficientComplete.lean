/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MiddleBinomialCoefficientComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Nat Filter Topology

namespace MetaMathlibExt.MiddleBinomialCoefficientCompleteTest

-- Positive test for `exists_density_one_padicValNat_centralBinom_bounds`.
example : ∃ S : Set ℕ, S.HasDensity 1 ∧
    ∀ m ∈ S, ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log m →
      (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) / (Real.log m / Real.log p) := by
  obtain ⟨S, hS, _, _, hgt3⟩ := exists_density_one_padicValNat_centralBinom_bounds
  exact ⟨S, hS, hgt3⟩

-- Positive test for `factorial_div_factorial_dvd_centralBinom_density_one` at `η = 1 / 2`.
example :
    ({m : ℕ | ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (1 / 2 : ℝ) * Real.log m →
        (m + k)! / m ! ∣ centralBinom m} : Set ℕ).HasDensity 1 := by
  apply factorial_div_factorial_dvd_centralBinom_density_one (1 / 2)
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2.5 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at this
      norm_num at this; linarith
    calc
      (4 : ℝ) < (2.5 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hpos]
  linarith

-- Positive test for `card_padicValNat_centralBinom_le_isLittleO`.
open scoped Classical in
example :
    (fun x : ℕ => ((((Finset.Icc 1 x).filter fun m => ∃ p : ℕ, p.Prime ∧
        p ≤ 2 * ⌊Real.exp (0.8 * Real.sqrt (Real.log x))⌋₊ ∧
          (padicValNat p (centralBinom m) : ℝ) ≤
            ((1 + ⌊Real.log x / Real.log p⌋₊ : ℕ) : ℝ) /
              Real.log ((1 + ⌊Real.log x / Real.log p⌋₊ : ℕ) : ℝ)).card : ℕ) : ℝ))
      =o[atTop] fun x : ℕ => (x : ℝ) :=
  card_padicValNat_centralBinom_le_isLittleO

-- Positive test for `choose_dvd_centralBinom_density_one`.
example :
    ({m : ℕ | ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log m)) →
        (m + k).choose k ∣ centralBinom m} : Set ℕ).HasDensity 1 :=
  choose_dvd_centralBinom_density_one

-- Negative boundary test for `factorial_div_factorial_dvd_centralBinom_density_one`:
-- dropping `η < 1 / log 4`, for `m = 16` and `k = 4` (with `k ≤ 2 * log 16`),
-- `(16 + 4)! / 16! = 17 * 18 * 19 * 20` has `v_2 = 3 > 1 = v_2(centralBinom 16)`,
-- so `(16 + 4)! / 16!` does not divide `centralBinom 16`.
example : ¬ ((16 + 4)! / 16 ! ∣ centralBinom 16) := by decide

end MetaMathlibExt.MiddleBinomialCoefficientCompleteTest
