/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Tests for Erdős Problem 1028 theta growth

The theta-growth theorem gives cubic upper and strictly positive cubic lower bounds
for `H (n * n)`, for all sufficiently large integers `n` starting at an integer at least two.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

open Filter
open MathlibExt.Combinatorics.ErdosProblem1028Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem1028ThetaGrowthHolds

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → (H (n * n) : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := thetaGrowth_holds.isBigO.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
  refine ⟨C, hC, max N 2, le_max_right _ _, fun n hn => ?_⟩
  have h := hN (n * n) (((le_max_left _ _).trans hn).trans (Nat.le_mul_self n))
  have hpow : ((n * n : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
    rw [Nat.cast_mul, ← pow_two, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg n)]
    exact Real.rpow_natCast _ _
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H (n * n))),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3), hpow] using h

example : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → c * (n : ℝ) ^ 3 ≤ (H (n * n) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := thetaGrowth_holds.isBigO_symm.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
  refine ⟨C⁻¹, inv_pos.mpr hC, max N 2, le_max_right _ _, fun n hn => ?_⟩
  have h := hN (n * n) (((le_max_left _ _).trans hn).trans (Nat.le_mul_self n))
  have hpow : ((n * n : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
    rw [Nat.cast_mul, ← pow_two, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg n)]
    exact Real.rpow_natCast _ _
  have h' : (n : ℝ) ^ 3 ≤ C * (H (n * n) : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H (n * n))),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3), hpow] using h
  rw [inv_mul_eq_div, div_le_iff₀ hC]
  simpa only [mul_comm] using h'

end MathlibExtTest.Combinatorics.ErdosProblem1028ThetaGrowthHolds
