/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedGapDiscountDesign
import Mathlib.Tactic

open InformationTheory Set

-- Scales (1,2) and (1+s,1-s) with s²=2/3 agree on the pilot moments.
-- An optimized probe separates them strictly better than a unit-scale probe.
example : let s := Real.sqrt (2/3); let L := fun a b z : ℝ =>
      z*((a+b)*z+2*a*b)/((a+b)*(z+a)*(z+b))
    ∃ u>0,|L 1 2 1-L (1+s) (1-s) 1| < |L 1 2 u-L (1+s) (1-s) u| := by
  intro s L; have sq : s^2=(2/3:ℝ) := Real.sq_sqrt (by norm_num)
  have sp : 0≤s := Real.sqrt_nonneg _
  obtain ⟨u,up,hit,all⟩ := unsigned_gap_discount_design (5/3) 3 (by norm_num) (by norm_num)
  have su : s<1 := by nlinarith only [sq,sq_nonneg (s-1)]
  have fit : 0<1+s ∧ 0<1-s ∧ (1+s)^2+(1-s)^2=(5/3)*((1+s)+(1-s)) ∧
      (1+s)^3+(1-s)^3=3*((1+s)+(1-s)) := by
    refine ⟨by linarith,by linarith,?_,?_⟩ <;> nlinarith only [sq]
  have h := all 1 2 (1+s) (1-s) (by norm_num) fit (by linarith) 1 (by norm_num)
  refine ⟨u,up,h.1.lt_of_ne (fun e => ?_)⟩; have eq := h.2.mp e; rw [←eq] at hit; norm_num at hit
