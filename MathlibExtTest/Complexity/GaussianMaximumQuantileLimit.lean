/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMaximumQuantileLimit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter ProbabilityTheory
open scoped Topology

example : let b := fun n : ℕ => cdfQuantile (gaussianReal 0 1) (1-1/(n:ℝ))
    Tendsto (fun n : ℕ => (cdf (gaussianReal 0 1) (b n))^n) atTop (𝓝 (Real.exp (-1))) := by
  intro b; simpa [b] using (gaussian_maximum_quantile_limit 0).2
