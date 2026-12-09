/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1028UpperBoundHolds
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Tests for the upper bound for Erdős Problem 1028

The upper-bound theorem gives a cubic upper bound for `H (n * n)` and a quadratic upper
bound for `H n`, for all sufficiently large integers `n` starting at an integer at least two.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

open Filter
open MathlibExt.Combinatorics.ErdosProblem1028Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem1028UpperBoundHolds

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → (H (n * n) : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := upperBound_holds.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
  refine ⟨C, hC, max N 2, le_max_right _ _, fun n hn => ?_⟩
  have h := hN (n * n) (((le_max_left _ _).trans hn).trans (Nat.le_mul_self n))
  have hpow : ((n * n : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
    rw [Nat.cast_mul, ← pow_two, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg n)]
    exact Real.rpow_natCast _ _
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H (n * n))),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3), hpow] using h

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → (H n : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := upperBound_holds.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
  refine ⟨C, hC, max N 2, le_max_right _ _, fun n hn => ?_⟩
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by
    have h2n : 2 ≤ n := (le_max_right _ _).trans hn
    exact_mod_cast h2n
  have h := hN n ((le_max_left _ _).trans hn)
  have hle : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (n : ℝ) ^ 2 := Real.rpow_natCast _ _
  have hlow : (H n : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H n)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using h
  exact hlow.trans (mul_le_mul_of_nonneg_left hle hC.le)

end MathlibExtTest.Combinatorics.ErdosProblem1028UpperBoundHolds
