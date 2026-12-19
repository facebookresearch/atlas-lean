/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredShockGapCap
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Check the normalized coordinates against the physical residual clocks.
-- Conditional on a private first event, the other private clock and the
-- shared clock race afresh. The factor two in the raw second moment cancels.
example (s d x : ℝ) (ps : 0<s) (pd : 1<d) (px : x∈Set.Ioo (0:ℝ) 1) :
    let a := s*(1-x)/2; let b := s*(1+x)/2; let c := s*(d-1)/2
    let w := b/(a+b); let u := 1/(a+c); let v := 1/(b+c)
    let m := w*u+(1-w)*v; let y := x^2/(d+x^2)
    c/(a+b+c)=(d-1)/(d+1) ∧ m=2*(d+x^2)/(s*(d^2-x^2)) ∧
      (w*u^2+(1-w)*v^2)/m^2-1=y*(1-(1+d)*y)/d := by
  intro a b c w u v m y
  have sum : a+b=s := by dsimp [a,b]; ring
  have du : a+c=s*(d-x)/2 := by dsimp [a,c]; ring
  have dv : b+c=s*(d+x)/2 := by dsimp [b,c]; ring
  have dx : 0<d-x := by linarith only [pd,px.2]
  have ds : 0<d+x := by linarith only [pd,px.1]
  have dp : 0<d := by linarith only [pd]
  have diff : 0<d^2-x^2 := by nlinarith only [mul_pos dx ds]
  have add : 0<d+x^2 := by positivity
  have W : w=(1+x)/2 := by dsimp only [w]; rw [sum]; dsimp only [b]; field_simp
  have M : m=2*(d+x^2)/(s*(d^2-x^2)) := by
    dsimp only [m,u,v]; rw [W,du,dv]; field_simp [ps.ne',diff.ne',dx.ne',ds.ne']; ring
  refine ⟨?_,M,?_⟩
  · rw [sum]; dsimp only [c]; field_simp; ring
  · rw [M]; dsimp only [u,v,y]; rw [W,du,dv]; field_simp [ps.ne',diff.ne',dx.ne',ds.ne',dp.ne',add.ne']; ring
