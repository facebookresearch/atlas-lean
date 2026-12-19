/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CarryoverPilotShrinkage
import Mathlib.Tactic

open InformationTheory

-- With variances 3 and 2, covariance 1, and unit pilot variance and bias bound,
-- the unique optimal coefficients are 4/7 on the second period and 2/7 on the pilot.
example (w v : ℝ) : let Q := fun w v : ℝ =>
      (3*(1-w)^2+2*w^2+2*1*w*(1-w))+1*v^2+((v-w)*1)^2
    Q w v=Q (4/7) (2/7) ↔ w=4/7 ∧ v=2/7 := by
  intro Q
  have e := (carryover_pilot_shrinkage 3 2 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.1 w v
  convert e using 1 <;> norm_num [Q]
