/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianScaleMixCurvature
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At precisions 1 and 3, a central height ratio exp(3) gives equal posterior
-- component masses at √3. The log curvature there is positive although the
-- density decreases strictly on the positive axis.
open Real in
example :
    let x := sqrt 3; let odds := exp 3*exp (-2*x^2/2); let p := odds/(1+odds)
    p=1/2 ∧ -(1:ℝ)-2*p+4*x^2*p*(1-p)=1 ∧ -x-2*x*p<0 := by
  intro x odds p; have h : x^2=3 := sq_sqrt (by norm_num); have px : 0<x := sqrt_pos.mpr (by norm_num)
  have o : odds=1 := by dsimp only [odds]; rw [h,←exp_add]; norm_num
  dsimp only [p]; rw [o,h]; norm_num; linarith only [px]
