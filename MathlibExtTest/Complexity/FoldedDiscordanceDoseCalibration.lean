/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedDiscordanceDoseCalibration
import Mathlib.Tactic

open MathlibExt.Probability

-- Start from weighed discordant rather than all binary pairs. A flip of the
-- recorded stratum odds has no effect on the reported squared-ratio statistic.
example (a b t w : ℝ) (pa : 0<a) (pb : 0<b) (pt : 0<t) (pw : 0<w) (wu : w<1) :
    let hit := fun x : ℝ => t*x/(1+t*x)
    let disc := fun x : ℝ => 2*hit x*(1-hit x)
    let odds := w*disc a/((1-w)*disc b)
    let k := Real.sqrt (w*a/((1-w)*b))
    let response := k*(1+b*t)/(1+a*t)
    odds=response^2 ∧ (response+1/response)^2=odds+2+1/odds := by
  intro hit disc odds k response
  have band := sub_pos.mpr wu
  have pm := div_pos (mul_pos pw pa) (mul_pos band pb)
  have sq : k^2=w*a/((1-w)*b) := Real.sq_sqrt pm.le
  have pk : 0<k := Real.sqrt_pos.mpr pm
  have pr : 0<response := by dsimp only [response]; positivity
  have pos a (ha : 0<a) : 0<1+t*a := by positivity
  have h x (hx : 0<x) : disc x=2*(t*x)/(1+t*x)^2 := by
    dsimp only [disc,hit]; field_simp [(pos x hx).ne']; ring
  have ref : odds=response^2 := by
    dsimp only [odds,response]; rw [h a pa,h b pb,div_pow,mul_pow,sq]
    field_simp [pt.ne',pb.ne',band.ne',(pos a pa).ne',(pos b pb).ne']
  refine ⟨ref,?_⟩; rw [ref]; field_simp [pr.ne']; ring
