/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSubTwo
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSubTwo

open Finset PowerSeries
open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSubTwo

-- The coefficient of X^k in the denominator equation gives an independent computation.
private lemma fibStep_coeff (s k : ℕ) :
    (fibStep s k : ℚ) - ∑ j ∈ Icc 1 s, (fibStep s (k - j) : ℚ) =
      if k = 1 then 1 else 0 := by
  have h := congrArg (coeff k (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF s)
  have hcoeff : coeff k (fibStepGF s) = (fibStep s k : ℚ) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF s 0 k
  simpa only [sub_mul, one_mul, sum_mul, map_sub, map_sum, coeff_X_pow_mul_fibStepGF,
    hcoeff, coeff_X] using h

private lemma fibStep_values (s : ℕ) (hs : s = 1 ∨ s = 3) :
    fibStep s 0 = 0 ∧ fibStep s 1 = 1 ∧ fibStep s 2 = 1 ∧
      fibStep s 3 = (if s = 1 then 1 else 2) := by
  rcases hs with rfl | rfl
  · have hr : Icc 1 1 = ({1} : Finset ℕ) := by decide
    have h1 := fibStep_coeff 1 1
    have h2 := fibStep_coeff 1 2
    have h3 := fibStep_coeff 1 3
    simp only [hr, sum_singleton] at h1 h2 h3
    norm_num at h1 h2 h3
    -- The constant coefficient of X * F is zero.
    have hz : (fibStep 1 0 : ℚ) = 0 := by
      simpa using (coeff_X_pow_mul_fibStepGF 1 1 0).symm
    rw [hz, sub_zero] at h1
    rw [h1, sub_eq_zero] at h2
    rw [h2, sub_eq_zero] at h3
    exact ⟨by exact_mod_cast hz, by exact_mod_cast h1, by exact_mod_cast h2,
      by simpa using (show fibStep 1 3 = 1 by exact_mod_cast h3)⟩
  · have hr : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    have h1 := fibStep_coeff 3 1
    have h2 := fibStep_coeff 3 2
    have h3 := fibStep_coeff 3 3
    simp only [hr, sum_insert (show 1 ∉ ({2, 3} : Finset ℕ) by decide),
      sum_insert (show 2 ∉ ({3} : Finset ℕ) by decide), sum_singleton] at h1 h2 h3
    have hz : (fibStep 3 0 : ℚ) = 0 := by
      simpa using (coeff_X_pow_mul_fibStepGF 3 1 0).symm
    norm_num [hz] at h1
    norm_num [hz, h1] at h2
    rw [sub_eq_zero] at h2
    norm_num [hz, h1, h2] at h3
    rw [sub_eq_zero] at h3
    exact ⟨by exact_mod_cast hz, by exact_mod_cast h1, by exact_mod_cast h2,
      by simpa using (show fibStep 3 3 = 2 by exact_mod_cast h3)⟩

private lemma jacobsthal_values : jacobsthalSeq 0 = 0 ∧ jacobsthalSeq 1 = 1 ∧ jacobsthalSeq 2 = 1 := by
  let J : PowerSeries ℚ := PowerSeries.mk fun k => (jacobsthalSeq k : ℚ)
  have h : (1 - X - 2 * X ^ 2) * J = X := jacobsthalSeries_denom
  rw [show (1 - X - 2 * X ^ 2) * J = J - X * J - X * (X * J) - X * (X * J) by ring] at h
  have h0 := congrArg (coeff 0 (R := ℚ)) h
  have h1 := congrArg (coeff 1 (R := ℚ)) h
  have h2 := congrArg (coeff 2 (R := ℚ)) h
  simp [J] at h0
  simp [J, coeff_succ_X_mul, h0] at h1
  simp [J, coeff_succ_X_mul, h0, h1, coeff_X, sub_eq_zero] at h2
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

-- At m = 3 and n = 3, both finite sums compute to 2 without the new theorem.
example : (∑ j ∈ range 4, fibStep 3 j * fibStep (3 - 2) (3 - j)) = 2 ∧
    jacobsthalSeq (3 - 1) + ∑ j ∈ range (3 - 1), jacobsthalSeq j *
      (fibStep (3 - 2) (3 - j) - fibStep 3 (3 - 2 - j)) = 2 := by
  obtain ⟨ha, hb, hc, hd⟩ := fibStep_values 1 (Or.inl rfl)
  obtain ⟨he, hf, hg, hh⟩ := fibStep_values 3 (Or.inr rfl)
  obtain ⟨h0, h1, h2⟩ := jacobsthal_values
  norm_num [sum_range_succ, ha, hb, hc, hd, he, hf, hg, hh, h0, h1, h2]

-- A client uses the identity at the smallest allowed convolution index.
example : (∑ j ∈ range 3, fibStep 3 j * fibStep 1 (2 - j)) =
    jacobsthalSeq 1 + jacobsthalSeq 0 * (fibStep 1 2 - fibStep 3 0) := by
  simpa only [show (2 : ℕ) + 1 = 3 by decide, show (3 : ℕ) - 2 = 1 by decide,
    show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) - 2 = 0 by decide, sum_range_one,
    Nat.sub_zero, Nat.zero_sub] using sum_fibStep_mul_sub_two 3 2 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSubTwo
