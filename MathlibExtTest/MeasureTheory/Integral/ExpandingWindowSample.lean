/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.ExpandingWindowSample

open MeasureTheory Set Filter
open scoped Topology

-- Zero scale is allowed at every index, so this includes plain expanding-window integration.
example (g : ℝ → ℝ) (hg : Integrable g) :
    Tendsto (fun n : ℕ ↦ ∫ x in Icc (-(n : ℝ)) (n : ℝ), g x) atTop (𝓝 (∫ x, g x)) := by
  have h := (tendsto_expanding_integral_affine_sample (f := fun _ ↦ (1 : ℝ)) (a := 0) hg
    aemeasurable_const ⟨1, fun _ ↦ by norm_num⟩ continuousAt_const tendsto_natCast_atTop_atTop
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))).2
  simpa using h

-- For a concrete bounded, nonconstant test the surviving value is sin(1), not an interval average.
example (g : ℝ → ℝ) (hg : Integrable g) : Tendsto (fun n : ℕ ↦ ∫ x in Icc (-(n : ℝ)) (n : ℝ),
    Real.sin (1 + x / (n : ℝ) ^ 2) * g x) atTop (𝓝 (Real.sin 1 * ∫ x, g x)) :=
  tendsto_integral_sample_at_one hg Real.continuous_sin.aemeasurable ⟨1, Real.abs_sin_le_one⟩
    Real.continuous_sin.continuousAt

-- The concrete discontinuous test fails in the limit, not merely at one index.
example : let f := ({1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
    let g := (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
    ¬Tendsto (fun n : ℕ ↦ ∫ x in Icc (-(n : ℝ)) (n : ℝ), f (1 + x / (n : ℝ) ^ 2) * g x)
      atTop (𝓝 (f 1 * ∫ x, g x)) := by
  dsimp only
  obtain ⟨_, _, _, hz, ho⟩ := singleton_sample_integral_counterexample
  intro ht
  rw [ho] at ht
  have he := (eventually_gt_atTop 0).mono (fun n hn ↦ hz n hn)
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm he)) ht)
