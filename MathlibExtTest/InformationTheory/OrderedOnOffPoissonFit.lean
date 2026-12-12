/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrderedOnOffPoissonFit
import Mathlib.Tactic

open Real InformationTheory

-- Three units of on-source exposure at rate one and one blank unit at rate
-- five give the unique fit (2,2), even with the source constrained nonnegative.
example (x y : ℝ) (yp : 0<y) (ord : y≤x) :
    let F := fun z w : ℝ => 3*(1*log z-z)+1*(5*log w-w)
    F x y=F 2 2 → x=2 ∧ y=2 := by
  intro F equal
  have h := ((ordered_on_off_poisson_fit 1 5 3 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 x y yp ord).2.2
  norm_num only [show ¬(5:ℝ)≤1 by norm_num,ite_false,
    show ((3:ℝ)*1+1*5)/(3+1)=2 by norm_num] at h
  exact h.mp equal
