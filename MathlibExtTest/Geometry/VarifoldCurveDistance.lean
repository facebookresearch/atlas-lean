/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.VarifoldCurveDistance

/-! # Tests for oriented varifold distance -/

open OrientedVarifold Metric

private def unitT : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
private def sample (p : ℝ × sphere (0 : ℝ) 1) : ℝ := p.2.val

private lemma density_one (f : ℝ × sphere (0 : ℝ) 1 → ℝ) (x : ℝ) :
    density f x 1 = f (x, unitT) := density_unit f x unitT

-- The unit interval has positive length; an odd tangent test changes sign on reversal.
example : arcIntegral id 0 1 sample = 1 := by
  simp [arcIntegral, density_one, sample, unitT]

example : arcIntegral (fun s : ℝ => 1 - s) 0 1 sample = -1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 sample = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one, sample, unitT]

-- An even test sees length, not signed displacement.
example : arcIntegral (fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = 1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one]

-- At one position the self-kernel is one but the opposite tangent gives exp(-4).
example : gaussianKernel 1 1 ((0 : ℝ), unitT) (0, -unitT) = Real.exp (-4) := by
  norm_num [gaussianKernel, unitT, Real.norm_eq_abs]

-- Zero speed has zero mass, even at different positions.
example : gaussianDistance 1 1 0 1 (fun _ : ℝ => (3 : ℝ)) (fun _ => 8) = 0 := by
  simp [gaussianDistance, arcIntegral, density]
