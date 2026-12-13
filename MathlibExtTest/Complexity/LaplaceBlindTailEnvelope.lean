/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LaplaceBlindTailEnvelope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

-- Starting from both sides of the centered Laplace CDF, not the deficit
-- expression: shift, fold, and divide the survival reading by its tail gain.
open Real
example (m t : ℝ) (pm : 0≤m) (pt : 0≤t) :
    let F := fun y : ℝ => if y≤0 then exp y/2 else 1-exp (-y)/2
    let S := 1-(F (t-m)-F (-t-m))
    let g := (exp m+1/exp m)/2
    1-exp t*S/g=(max 0 (exp m-exp t))^2/(1+(exp m)^2) := by
  intro F S g; let u := exp m; let v := exp t
  have pu : 0<u := exp_pos _; have pv : 0<v := exp_pos _
  have low : -t-m≤0 := by linarith only [pt,pm]
  have tail : F (-t-m)=1/(2*u*v) := by
    dsimp only [F]; rw [ite_eq_left low,exp_sub,exp_neg]; dsimp only [u,v]; ring
  have norm : g=(u^2+1)/(2*u) := by dsimp only [g,u]; field_simp
  dsimp only [S]; rw [tail,norm]; change 1-v*(1-(F (t-m)-1/(2*u*v)))/_= _
  by_cases right : t≤m
  · have h : F (t-m)=v/(2*u) := by
      dsimp only [F]; rw [ite_eq_left (sub_nonpos.mpr right),exp_sub]; dsimp only [u,v]; ring
    rw [h,max_eq_right (sub_nonneg.mpr (exp_le_exp.mpr right))]; change _=(u-v)^2/(1+u^2)
    field_simp [pu.ne',pv.ne',(by positivity : u^2+1≠0),(by positivity : 1+u^2≠0)]; ring
  · have h : F (t-m)=1-u/(2*v) := by
      dsimp only [F]; rw [ite_eq_right (not_le.mpr (sub_pos.mpr (lt_of_not_ge right))),neg_sub,
        exp_sub]; dsimp only [u,v]; ring
    rw [h,max_eq_left (sub_nonpos.mpr (exp_le_exp.mpr (le_of_not_ge right)))]; change _=0^2/(1+u^2)
    field_simp [pu.ne',pv.ne',(by positivity : u^2+1≠0),(by positivity : 1+u^2≠0)]; ring
