/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoSidedPrototypeErrorBalance
import Mathlib.Tactic

open MeasureTheory Set Real InformationTheory

-- At intensities 2 and 3 and prices 4 and 1, the balanced weighted loss is 1/6.
example : let T := fun u v z : ℝ => ∫ x in Ioi (0:ℝ),(1/v)*exp (-x/v)*exp (-(x+z)/u)
    let M := fun u v : ℝ => ∫ z in Ioi (0:ℝ),T u v z
    max (4*M (1/8) (1/4)) (M (1/4) (1/8))=1/6 := by
  intro T M
  have e := (two_sided_prototype_error_balance 2 3 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1
  convert e using 1 <;> norm_num [T,M]
