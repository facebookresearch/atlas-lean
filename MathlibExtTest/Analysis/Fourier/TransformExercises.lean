/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.TransformExercises
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Complex MeasureTheory Set

-- The unit interval at frequency `u ≠ 0`.
example {u : ℝ} (hu : u ≠ 0) :
    ∫ x : ℝ, exp (u * x * I) * (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x =
      (exp (u * I) - 1) / (I * u) := by
  rw [(FourierTransformExercises.fourier_indicator_Icc zero_le_one u).1 hu]
  simp

-- At frequency zero the transform of `χ[a,b]` is the length `b - a`.
example : ∫ x : ℝ, exp ((0 : ℝ) * x * I) * (Icc (2 : ℝ) 5).indicator (fun _ ↦ (1 : ℂ)) x = 3 := by
  rw [(FourierTransformExercises.fourier_indicator_Icc (by norm_num) 0).2]
  norm_num

-- The symmetric interval `[-1, 1]` gives `2 sin u / u`.
example {u : ℝ} (hu : u ≠ 0) :
    ∫ x : ℝ, exp (u * x * I) * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x =
      2 * Real.sin u / u := by
  simpa using FourierTransformExercises.fourier_indicator_Icc_neg zero_le_one hu

-- The Gaussian is positive and integrable, so its transform is strictly smaller away from `0`.
example {y : ℝ} (hy : y ≠ 0) :
    ‖∫ x : ℝ, exp (y * x * I) * Real.exp (-x ^ 2)‖ < ∫ x : ℝ, Real.exp (-x ^ 2) := by
  have h := FourierTransformExercises.norm_fourier_lt_of_pos (f := fun x ↦ Real.exp (-x ^ 2))
    (by simpa using integrable_exp_neg_mul_sq one_pos) (fun x ↦ Real.exp_pos _) hy
  simpa using h
