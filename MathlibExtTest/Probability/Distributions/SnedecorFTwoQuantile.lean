/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.SnedecorFTwoQuantile
import Mathlib.Tactic

open ProbabilityTheory

-- With two degrees on each side the median is one.
example : cdf (snedecorFMeasure 2 2) 1 = 1 / 2 := by
  rw [SnedecorF.two_df_cdf (by decide) (by norm_num)]
  norm_num
