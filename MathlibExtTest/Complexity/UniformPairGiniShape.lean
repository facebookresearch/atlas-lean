/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformPairGiniShape
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Integrate the wider triangular difference against the narrower one. F is a
-- primitive of (b−y) times the conditional absolute distance on 0≤y≤b≤a.
example (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    2*(∫ y in (0:ℝ)..b,(b-y)*(a/3+y^2/a-y^3/(3*a^2)))/b^2=a/3+b^2/(6*a)-b^3/(30*a^2) := by
  let F := fun y : ℝ => a*(b*y-y^2/2)/3+(b*y^3/3-y^4/4)/a-
      (b*y^4/4-y^5/5)/(3*a^2)
  let f := fun y : ℝ => (b-y)*(a/3+y^2/a-y^3/(3*a^2))
  have der y : HasDerivAt F (f y) y := by
    have l := ((((hasDerivAt_id y).const_mul b).sub ((hasDerivAt_pow 2 y).div_const 2)).const_mul a).div_const 3
    have m := ((((hasDerivAt_pow 3 y).const_mul b).div_const 3).sub ((hasDerivAt_pow 4 y).div_const 4)).div_const a
    have r := ((((hasDerivAt_pow 4 y).const_mul b).div_const 4).sub ((hasDerivAt_pow 5 y).div_const 5)).div_const (3*a^2)
    exact ((l.add m).sub r).congr_deriv (by dsimp only [f]; field_simp; ring)
  have cont : Continuous f := by dsimp only [f]; fun_prop
  change 2*(∫ y in (0:ℝ)..b,f y)/b^2=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y) (cont.intervalIntegrable 0 b)]
  dsimp only [F]; field_simp; ring
