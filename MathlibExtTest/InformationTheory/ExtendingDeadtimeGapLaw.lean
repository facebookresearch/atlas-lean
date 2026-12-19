/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtendingDeadtimeGapLaw
import Mathlib.Tactic

open Real InformationTheory

-- At dead time log 2, input rates one and two produce the same gap transform
-- at every positive Laplace argument. Both have recorded rate one half.
example (s : ℝ) (hs : 0 < s) :
    let d := log 2
    let y := fun a : ℝ => a * exp (-a*d)
    let F := fun a : ℝ => y a * exp (-s*d) / (s+y a*exp (-s*d))
    F 2 = F 1 := by
  intro d y F
  have h := (extending_deadtime_gap_law 1 d s (by norm_num)
    (log_nonneg (by norm_num)) hs).2.2.1 2 (by norm_num)
  apply h.mpr
  change 2*exp (-(2:ℝ)*log 2)=1*exp (-(1:ℝ)*log 2)
  rw [show -(2:ℝ)*log 2= -(log 2+log 2) by ring]
  norm_num [exp_neg,exp_add,exp_log]
