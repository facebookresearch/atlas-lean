/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedAnchorContestTurn
import Mathlib.Tactic

-- The player reused in every contest is Bernoulli p. Conditional on its type,
-- each of the other players is independently drawn and ties use fresh coins.
example :
    let star := fun (p t : ℚ) (n : ℕ) =>
      p*(p+(1-p)*t)^n+(1-p)*(p*t)^n
    let a := star (2/5) (17/24); let b := star (3/5) (7/24)
    a 1=1/2 ∧ b 1=1/2 ∧ a 2=b 2 ∧ a 3≠b 3 := by norm_num

example (x d : ℝ) (px : 0<x) (pd : 0<d) :
    let p := x/(1+x); let q := d/(1+d)
    let t := (q-p^2)/(2*p*(1-p))
    let C := p*(p+(1-p)*t)^2+(1-p)*(p*t)^2-q^2
    p^2+2*t*p*(1-p)=q ∧ C*4*(1+d)^2=(x^2+d)^2/(x*(1+x)^2) := by
  intro p q t C
  have pp : 0<p := div_pos px (by positivity)
  have gap : 1-p=1/(1+x) := by dsimp only [p]; field_simp; ring
  have v := one_div_pos.mpr (show 0<1+x by positivity)
  dsimp only [C,t]; rw [gap]; dsimp only [p,q]; constructor <;> field_simp <;> ring
