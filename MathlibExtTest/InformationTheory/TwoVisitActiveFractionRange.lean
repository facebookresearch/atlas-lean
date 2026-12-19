/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoVisitActiveFractionRange
import Mathlib.Tactic

open InformationTheory

-- The two moments force the prevalence of active individuals into [1/2,2/3],
-- and every value there can be realized with the displayed three propensity levels.
example (f : ℝ) : f∈Set.Icc (1/2:ℝ) (2/3) ↔ ∃ a b c : ℝ,
    0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=f ∧ f≤1 ∧ (1/4)/f∈Set.Icc (1/4:ℝ) (3/4) ∧
      a*(1/4)+b*((1/4)/f)+c*(3/4)=1/4 ∧ a*(1/4)^2+b*((1/4)/f)^2+c*(3/4)^2=1/8 := by
  have h := (two_visit_active_fraction_range (1/4) (3/4) (1/4) (1/8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 f
  convert h using 1; norm_num
