/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SeparatedRateInspection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The explicit common upper bound for every fixed exposure tends to zero,
-- in contrast to the separated-rate two-time design's positive guarantee.
open Real Filter Topology in
example : Tendsto (fun m : ℝ => max (1/m) (m*exp (-m))) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℝ => m*exp (-m)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have r : Tendsto (fun m : ℝ => 1/m) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero
  simpa only [max_self] using r.max h
