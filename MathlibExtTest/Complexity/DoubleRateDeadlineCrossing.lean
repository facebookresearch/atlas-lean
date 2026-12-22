/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DoubleRateDeadlineCrossing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ t∈Set.Ioo (3/5:ℝ) (2/3),t^2+t=1 ∧
    ∀ q∈Set.Ioo (0:ℝ) 1,(1-q<(1-q^2)^2 ↔ q<t) := by
  obtain ⟨t,⟨ht,law⟩,_⟩ := (double_rate_deadline_crossing 1 1 (by decide) (by decide)).2.2.2
  have l : (1/3:ℝ)<t := by convert ht.1 using 1; norm_num
  have tpos : 0<t := lt_trans (by norm_num : (0:ℝ)<1/3) l
  have inT := (law t ⟨tpos,ht.2⟩).1.mpr rfl
  have f : (t^2+t-1)*t*(t-1)=0 := by norm_num at inT; linear_combination inT
  have n := (mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr ht.2.ne)
  have root := (mul_eq_zero.mp n).resolve_right tpos.ne'
  have low := (law (3/5) (by norm_num)).2.mp (by norm_num)
  refine ⟨t,⟨low,?_⟩,by linarith only [root],fun q h => by simpa using (law q h).2⟩
  by_contra! rev; nlinarith only [root,rev,mul_nonneg (sub_nonneg.mpr rev) (show 0≤t+2/3 by positivity)]
