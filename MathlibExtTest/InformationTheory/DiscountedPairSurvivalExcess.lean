/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscountedPairSurvivalExcess
import Mathlib.Tactic

open InformationTheory

-- Whatever the competing pair of rates, reproducing these three zero-discount
-- readings identifies root odds two and a root recruitment multiplier of two.
example (a b x g : ℝ) (ap : 0<a) (ab : a<b) (xp : 0<x) (gp : 1<g) :
    let p := fun u : ℝ => u^2/(1+u^2)
    let L := fun u : ℝ => p u/(2*a)+(1-p u)/(2*b)-
      ((p u)^2/(2*a)+2*p u*(1-p u)/(a+b)+(1-p u)^2/(2*b))
    (L x,L (x*g),L (x/g))=(1/75,4/867,1/48) → x=2 ∧ g=2 := by
  intro p L h
  have e := (discounted_pair_survival_excess a b x g 1 2 2 2 0 ap ab (by norm_num)
    (by norm_num) xp (by norm_num) gp (by norm_num) le_rfl).mp (by
      convert h using 1 <;> norm_num [L,p])
  exact ⟨e.1,e.2.1⟩
