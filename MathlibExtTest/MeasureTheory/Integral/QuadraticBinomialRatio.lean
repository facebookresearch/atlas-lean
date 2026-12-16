/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.QuadraticBinomialRatio
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory Real
open scoped Topology

-- The atom with q = 0 keeps its varying test value, and the other atom loses it.
example (g : ℕ → Bool → ℝ) (hb : ∀ n b, |g n b| ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∫ b : Bool, |((1 + n * (if b then (0 : ℝ) else 1)) /
      (1 + (if b then (0 : ℝ) else 1)) ^ n) * g n b - (if b then g n b else 0)|
      ∂Measure.count) atTop (𝓝 0) := by
  let q (b : Bool) : ℝ := if b then 0 else 1
  have H := binomial_ratio_zero_set_l1 (μ := Measure.count) (q := q) Measurable.of_discrete
    (fun b ↦ by cases b <;> norm_num [q]) (g := g) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall (hb n))
  apply H.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  cases b <;> simp [q]

-- At an atom with positive q, the zero-set correction disappears completely.
example : Tendsto (fun n : ℕ ↦ |(1 + (n : ℝ) * 3) / (1 + 3 : ℝ) ^ n|) atTop (𝓝 0) := by
  have H := binomial_ratio_zero_set_l1 (μ := Measure.dirac true) (q := fun _ : Bool ↦ (3 : ℝ))
    measurable_const (fun _ ↦ by norm_num) (g := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ aemeasurable_const)
    (integrable_const (1 : ℝ)) (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
  simpa using H

-- Lebesgue measure gives the same limit on the closed interval, despite the special point x = 0.
example : Tendsto (fun n : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, (1 + n * x ^ 2) / (1 + x ^ 2) ^ n *
    log (2 + cos (x / n))) atTop (𝓝 0) := by
  simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one] using
    quadratic_binomial_ratio_log_cos_tendsto_zero
