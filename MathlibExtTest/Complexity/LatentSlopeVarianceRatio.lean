/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LatentSlopeVarianceRatio
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (h : ℝ) (big : 1 < h) :
    (2-h*2+sqrt ((2-h*2)^2+4*h*1^2))/(2*1) < 1 := by
  have anti := (latent_slope_variance_ratio 2 2 1 (by norm_num) (by norm_num) (by norm_num)).2.2.1
  have lt := anti (show (1:ℝ)∈Set.Ioi 0 by norm_num) (show h∈Set.Ioi (0:ℝ) from zero_lt_one.trans big) big
  norm_num at lt ⊢; exact lt
