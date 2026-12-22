/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SeparatedPeakHeightKernel
import Mathlib.Tactic

open Set MeasureTheory InformationTheory

-- With thresholds zero and one half, conditioning on the middle reading gives
-- a joint probability of 109/960, not the product of the two marginal tails.
example : let H := fun (z h : ℝ) => ∫ x in max z h..1,x
    (∫ z in (0:ℝ)..1,H z 0*H z (1/2))= 109/960 := by
  intro H
  have e := (separated_peak_height_kernel 0 (1/2) (by norm_num) (by norm_num) (by norm_num)).2.1
  convert e using 1; norm_num
