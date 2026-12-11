/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.CircularRegressionEquilibrium

open Cslib.Crypto.CircularRegression

-- With zero attraction the location plays no role: the density derivative vanishes everywhere.
example (μ θ : ℝ) : deriv (vonMisesDensity μ 0) θ = 0 := by
  have h := vonMises_zeroFlux 0 1 μ θ one_ne_zero
  norm_num at h
  linarith
