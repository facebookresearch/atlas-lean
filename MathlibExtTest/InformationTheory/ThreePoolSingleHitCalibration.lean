/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreePoolSingleHitCalibration
import Mathlib.Tactic

open InformationTheory

-- Equal readings for sizes one and two are informative, not an inversion failure.
example (b g q : ℝ) (lb : 0≤b) (ub : b+g≤1) (gp : 0<g) (qp : 0<q) (qu : q<1)
    (one : b+g*q=3/8) (two : b+2*g*q*(1-q)=3/8) (three : b+3*g*q*(1-q)^2=5/16) :
    b=1/8 ∧ g=1/2 ∧ q=1/2 := by
  have z := ((three_pool_single_hit_calibration (3/8) (3/8) (5/16)).1 b g q).mp
    ⟨⟨lb,ub,gp,qp,qu⟩,one,two,three⟩
  convert z.2.2 using 1 <;> norm_num [Real.sqrt_div]
