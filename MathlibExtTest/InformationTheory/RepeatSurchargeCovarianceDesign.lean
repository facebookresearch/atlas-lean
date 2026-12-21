/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepeatSurchargeCovarianceDesign
import Mathlib.Tactic

open InformationTheory

-- Correlation one half and price four per pair give effective surcharge five,
-- so exactly five sixths of the budget should go to pairs.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let Q := fun t x y : ℝ => ((1-t)*x^2+t/4*((x+y/(1+1/2))^2+(x-y/(1-1/2))^2))/2
    let D := fun t => Q t 1 0*Q t 0 1-((Q t 1 1-Q t 1 0-Q t 0 1)/2)^2
    D t=D (5/6) ↔ t=5/6 := by
  intro Q D
  have z := ((repeat_surcharge_covariance_design (1/2) 4 (by constructor <;> norm_num)
    (by norm_num)).2.2.2.2.1 t ht).2
  convert z using 1 <;> norm_num [Q,D]
