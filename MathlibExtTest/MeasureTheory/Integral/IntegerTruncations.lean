/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.IntegerTruncations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real Filter Topology MeasureTheory intervalIntegral

-- A quarter of the way to the first integer the integral has already reached one.
example : (∫ x in 0..(1/4 : ℝ), (2 * π) * cos ((2 * π) * x)) = 1 := by
  rw [integral_two_pi_mul_cos, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]

-- Forward direction: a convergent improper integral has a vanishing last-cell contribution.
example {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (h : Tendsto (fun b : ℝ => ∫ x in 0..b, f x) atTop (𝓝 L)) :
    Tendsto (fun b : ℝ => ∫ x in (⌊b⌋₊ : ℝ)..b, f x) atTop (𝓝 0) :=
  ((tendsto_integral_iff_nat_and_remainder (fun a b _ _ => hf.intervalIntegrable a b)).mp h).2

-- Reverse direction with zero integrand, including the cell containing the initial endpoint.
example : Tendsto (fun b : ℝ => ∫ _ in 0..b, (0 : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_integral_iff_nat_and_remainder (f := fun _ => 0) (by simp)).mpr
  simp

-- For the witness, even though integer truncations tend to zero the remainder does not.
example : ∃ f : ℝ → ℝ, Continuous f ∧
    ¬ Tendsto (fun b : ℝ => ∫ x in (⌊b⌋₊ : ℝ)..b, f x) atTop (𝓝 0) := by
  obtain ⟨f, hc, hi, hn, hno⟩ := exists_integral_nat_limit_not_improper_limit
  exact ⟨f, hc, fun hr => hno ⟨0, (tendsto_integral_iff_nat_and_remainder
    (fun a b _ _ => hi a b)).mpr ⟨hn, hr⟩⟩⟩
