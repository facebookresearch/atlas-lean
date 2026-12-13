/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Asymptotics.GaussianEndpointExpansion
import MathlibExt.Analysis.IntegralLimitExamples
import Mathlib.Tactic.NormNum

open Set Filter Real MathlibExt.GaussianEndpoint
open scoped Topology

-- The first endpoint approximation on [1,2] is an upper bound; its excess is at most the
-- second endpoint term. Both endpoints contribute, even for a fixed finite positive parameter.
example {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-3*t)/2)/(2*t) - (∫ x in (1 : ℝ)..2, Real.exp (-t*(x^2-1))) ∈
      Icc 0 ((1 - Real.exp (-3*t)/8)/(2*t)^2) := by
  have H := signed_remainder_bounds (a := 1) (b := 2) (by norm_num) (by norm_num) ht 1
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at H
  obtain ⟨lo, hi⟩ := H
  constructor <;> ring_nf at * <;> linarith

-- At order zero on [1,2] the integral lies between zero and the first endpoint term.
example {t : ℝ} (ht : 0 < t) :
    (∫ x in (1 : ℝ)..2, Real.exp (-t*(x^2-1))) ∈ Icc 0 ((1 - Real.exp (-(t*3))/2)/(2*t)) := by
  have H := signed_remainder_bounds (a := 1) (b := 2) (by norm_num) (by norm_num) ht 0
  norm_num at H ⊢; exact H

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.4, p. 243 asks for the unscaled
-- limit on [1,2], already on main. Applying the new weighted limit also gives its leading rate.
example : Tendsto (fun n : ℕ ↦ ∫ x in (1 : ℝ)..2, Real.exp (-(n : ℝ)*x^2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ 2 * n * Real.exp n * ∫ x in (1 : ℝ)..2, Real.exp (-(n : ℝ)*x^2))
      atTop (𝓝 1) := by
  refine ⟨by simpa only [neg_mul] using Real.tendsto_integral_exp_neg_mul_sq, ?_⟩
  have H := (weighted_endpoint_limit (a := 1) (b := 2) (by norm_num) (by norm_num) 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  norm_num only [Nat.mul_zero, pow_zero, div_one, one_pow, Nat.zero_add, Function.comp_def] at H
  apply H.congr; intro n
  rw [mul_assoc (2 * (n : ℝ))]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro x _
  change Real.exp _ = Real.exp _ * Real.exp _
  rw [← Real.exp_add]; congr 1; ring

-- The signed first-order remainder on [1,2] has scaled limit one, not just a bounded limsup.
example : Tendsto (fun t : ℝ ↦ (2*t)^2 * ((1 - Real.exp (-3*t)/2)/(2*t) -
    ∫ x in (1 : ℝ)..2, Real.exp (-t * (x^2-1)))) atTop (𝓝 1) := by
  have H := scaled_remainder_limit (a := 1) (b := 2) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at H
  apply H.congr; intro t; ring_nf
