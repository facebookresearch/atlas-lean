/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ClassStratifiedThresholdPosterior
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- The median for bracket [1/5,1/2] is 1/3 rather than the midpoint 7/20.
example : let Z := ∫ t in (1/5:ℝ)..(1/2),1/(t*(1-t))
    (∫ t in (1/5:ℝ)..(1/3),1/(t*(1-t)))/Z=1/2 := by
  intro Z
  have h := (class_stratified_threshold_posterior (1/5) (1/2) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.1 (1/3) (by constructor <;> norm_num)
  apply h.mpr
  norm_num [Real.sqrt_div]
