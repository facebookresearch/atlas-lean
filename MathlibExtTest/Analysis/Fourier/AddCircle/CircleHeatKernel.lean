/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.AddCircle.CircleHeatKernel

open Complex Real Filter Topology MathlibExt.Analysis.Fourier
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

namespace MathlibExtTest.Analysis.Fourier.AddCircle.CircleHeatKernel

-- For `t = 1` the series converges absolutely at every point of the circle.
example (θ : T) :
    Summable fun j : ℤ => ‖(Real.exp (-1 * (j : ℝ) ^ 2) : ℂ) * fourier j θ‖ :=
  summable_circleHeatKernel one_pos θ

-- At the angle `0` every character is `1`, so `H_t(0) = ∑ e^{-t j²}`.
example (t : ℝ) :
    circleHeatKernel t ((0 : ℝ) : T) = ∑' j : ℤ, (Real.exp (-t * (j : ℝ) ^ 2) : ℂ) := by
  rw [circleHeatKernel_coe]
  simp

-- Shifting a real angle by `2π` does not change the kernel.
example (t θ : ℝ) :
    circleHeatKernel t ((θ + 2 * π : ℝ) : T) = circleHeatKernel t (θ : T) :=
  periodic_circleHeatKernel t θ

-- For `t ≤ 0` every term has norm at least `1`, the series diverges, and the definition gives `0`.
example {t : ℝ} (ht : t ≤ 0) (θ : T) : circleHeatKernel t θ = 0 := by
  apply tsum_eq_zero_of_not_summable
  intro hs
  have hge : ∀ j : ℤ, (1 : ℝ) ≤ ‖(Real.exp (-t * (j : ℝ) ^ 2) : ℂ) * fourier j θ‖ := by
    intro j
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.one_le_exp (by nlinarith [sq_nonneg (j : ℝ)])
  have h := hs.tendsto_cofinite_zero.norm
  rw [norm_zero] at h
  obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  exact absurd (hge j) (not_le.2 hj)

end MathlibExtTest.Analysis.Fourier.AddCircle.CircleHeatKernel
