/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LaplaceShiftThresholdFormulas
import Mathlib.Tactic

open Real InformationTheory

-- At displacement log 4, u = 1/4 falls strictly between the knots and gives S (t - d) = 3/4.
example : let S := fun x : ℝ => if 0 ≤ x then exp (-x)/2 else 1-exp x/2
    ∃ t : ℝ, S t = 1/4 ∧ S (t-log 4) = 3/4 := by
  intro S
  have h := (laplace_shift_threshold_formulas (log 4) (log_pos (by norm_num))).2
    (1/4) ⟨by norm_num,by norm_num⟩
  refine ⟨_,h.1,?_⟩; convert h.2 using 1
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<4)]; norm_num
