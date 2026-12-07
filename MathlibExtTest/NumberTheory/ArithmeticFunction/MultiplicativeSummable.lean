/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import Mathlib.Analysis.PSeries

open MetaMathlibExt

-- The criterion recovers the absolute convergence of `∑ 1 / n ^ 2` from the bounds
-- `1 / p ^ (2k + 2) ≤ (1 / p ^ 2) (1 / 4) ^ k` at prime powers.
example : Summable fun n : ℕ => ‖((n : ℂ) ^ 2)⁻¹‖ := by
  let F : ArithmeticFunction ℂ := ⟨fun n => ((n : ℂ) ^ 2)⁻¹, by simp⟩
  have hF : F.IsMultiplicative :=
    ⟨by simp [F], fun {m n} _ => by simp [F, mul_pow]; ring⟩
  have hsum := summable_of_prime_power_bound hF (b := fun p => 1 / (p : ℝ) ^ 2)
    (d := fun k => (1 / 4 : ℝ) ^ k) (Real.summable_one_div_nat_pow.mpr one_lt_two)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun _ => by positivity) (fun _ => by positivity) (fun p k hp => by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith
      show ‖(((p ^ (k + 1) : ℕ) : ℂ) ^ 2)⁻¹‖ ≤ 1 / (p : ℝ) ^ 2 * (1 / 4) ^ k
      rw [norm_inv, norm_pow, Complex.norm_natCast, Nat.cast_pow]
      have heq : (((p : ℝ) ^ (k + 1)) ^ 2)⁻¹ = 1 / (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) ^ k := by
        rw [one_div, inv_pow, ← mul_inv]
        congr 1
        ring
      rw [heq]
      gcongr)
  exact hsum
