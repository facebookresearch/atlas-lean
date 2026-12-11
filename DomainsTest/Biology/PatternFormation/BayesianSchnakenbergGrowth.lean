/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.BayesianSchnakenbergGrowth

/-! The stationary and growing cases give different dilution and diffusion coefficients. -/

open Biology.BayesianSchnakenbergGrowth
open scoped ContDiff

example (t : ℝ) : growthScale 1 1 0 t = 1 := by
  simp [growthScale_zeroCoordinate]

example : deriv (fun t : ℝ ↦ (1 + t) ^ 2) 1 / (1 + 1 : ℝ) ^ 2 = 1 := by
  have h := relativeVolumeRate 2 ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_id' 1))
    (by norm_num)
  norm_num at h ⊢
  exact h

example {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Laplacian.laplacian f (2 * x) = Laplacian.laplacian (fun z ↦ f (2 * z)) x / 4 := by
  have h := laplacian_dilation hf (by norm_num : (0 : ℝ) < 2) x
  norm_num [smul_eq_mul] at h ⊢
  exact h
