/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasedInspectionTimeDesign
import Mathlib.Tactic

open Real InformationTheory

-- With delivery probability one half, the classical equally spaced design
-- has strictly larger risk than the optimal placement.
example : let k : ℝ := 1/(1+1/2+sqrt (1-1/2+(1/2)^2))
    let R := fun x z : ℝ => ((1-(1/2:ℝ))^2+(1/2)*(1-1/2)*(x^3+(1-x)^3+z^3+(1-z)^3)+
      (1/2)^2*(x^3+(1-x-z)^3+z^3))/12
    R k k<R (1/3) (1/3) := by
  intro k R
  have v := erased_inspection_time_design (1/2) (by norm_num) (by norm_num)
  have h := v.2.2.2.2 (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_le_of_ne h.1; intro e
  have bad := v.2.2.2.1.mp ((h.2.mp e.symm).1.symm); norm_num at bad
