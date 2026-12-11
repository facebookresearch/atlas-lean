/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Tests for a right half-plane root beyond the critical shifted-exponential delay.

* At `γ = 1`, `δ = 1`: the critical delay is below `2`, so the characteristic equation at
  `d = 2` has a root with positive real part, unfolded to its real and imaginary equations.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos

open Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
open MetaMathlibExt.ShiftedExponentialDelay

/-- The critical delay at `γ = δ = 1` is below `2`. -/
private theorem criticalDelay_one_one_lt_two : criticalDelay 1 1 < 2 := by
  have hω1 : 0 < criticalFrequency 1 1 :=
    criticalFrequency_pos one_ne_zero one_ne_zero
  have hωsq : criticalFrequency 1 1 ^ 2 = (-1 + √5) / 2 := by
    have h := criticalFrequency_sq (1 : ℝ) (1 : ℝ)
    norm_num at h
    linarith [h]
  have h5 : (2.236 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hπ2 : π ^ 2 < 3.1416 ^ 2 := by
    have h1 : (0 : ℝ) < 3.1416 - π := by linarith [Real.pi_lt_d4]
    have h2 : (0 : ℝ) < 3.1416 + π := by linarith [Real.pi_pos]
    have h3 := mul_pos h1 h2
    linarith [h3]
  have h314 : (3.1416 : ℝ) ^ 2 < 9.888 := by norm_num
  have hπω : π ^ 2 < 8 * (√5 - 1) := by linarith [hπ2, h314, h5]
  have hsq2 : π ^ 2 < (4 * criticalFrequency 1 1) ^ 2 := by
    have e1 : (4 * criticalFrequency 1 1) ^ 2 = 16 * criticalFrequency 1 1 ^ 2 := by
      ring
    have e2 : (16 : ℝ) * criticalFrequency 1 1 ^ 2 = 8 * (√5 - 1) := by
      linarith [hωsq]
    linarith [hπω, e1, e2]
  have h4ω : (0 : ℝ) < 4 * criticalFrequency 1 1 := mul_pos (by norm_num) hω1
  have hπω4 : π < 4 * criticalFrequency 1 1 := by
    have h := abs_lt_of_sq_lt_sq hsq2 h4ω.le
    rwa [abs_of_pos Real.pi_pos] at h
  have hθ : arctan (1 / criticalFrequency 1 1) < 2 * criticalFrequency 1 1 := by
    have h1 := arctan_lt_pi_div_two (1 / criticalFrequency 1 1)
    linarith [h1, hπω4]
  rw [criticalDelay_eq_arctan one_pos one_pos, div_lt_iff₀ hω1]
  linarith [hθ]

/-- At `γ = δ = 1`, `d = 2`, the characteristic equation has a root with positive real
part. -/
example : ∃ z : ℂ, charFun 1 1 2 z = 0 ∧ 0 < z.re :=
  shiftedExpDelay_exists_root_re_pos one_pos one_pos criticalDelay_one_one_lt_two

/-- The root equations unfolded at `γ = δ = 1`, `d = 2`. -/
example : ∃ x y : ℝ, 0 < x ∧
    x ^ 2 - y ^ 2 + x + exp (-(x * 2)) * cos (y * 2) = 0 ∧
    2 * x * y + y - exp (-(x * 2)) * sin (y * 2) = 0 := by
  obtain ⟨z, hz, hre⟩ :=
    shiftedExpDelay_exists_root_re_pos one_pos one_pos criticalDelay_one_one_lt_two
  rw [charFun_eq_zero_iff] at hz
  refine ⟨z.re, z.im, hre, ?_, ?_⟩
  · linear_combination hz.1
  · linear_combination hz.2

end DomainsTest.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
