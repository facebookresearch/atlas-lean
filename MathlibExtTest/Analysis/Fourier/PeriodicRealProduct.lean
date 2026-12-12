/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.PeriodicRealProduct

/-! The normalization of the zero mode uses the length of the period. -/

example : fourierCoeffOn (by norm_num : (0 : ℝ) < 3) (fun _ : ℝ ↦ (2 : ℂ)) 0 = 2 := by
  have h := PeriodicRealFourier.coeff_zero (by norm_num : (0 : ℝ) < 3) (fun _ ↦ 2)
  norm_num at h ⊢
  exact h
