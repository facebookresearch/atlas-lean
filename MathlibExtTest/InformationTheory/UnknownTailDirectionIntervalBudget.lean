/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownTailDirectionIntervalBudget
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- At orientation odds nine to one, one gap unit of exterior width is all
-- allocated to the favored side; the unconditional noncoverage is 2/5.
example : let miss := fun a : ℝ => ∫ d in Ioi (0:ℝ),exp (-d)*exp (-2*a*d)
    ((3:ℝ)^2*miss 1+miss 0)/(1+3^2)=2/5 := by
  intro miss
  have h := (unknown_tail_direction_interval_budget 1 3 (by norm_num) (by norm_num)).2.2.2.2.2
    (by norm_num)
  convert h using 1 <;> norm_num [miss]
