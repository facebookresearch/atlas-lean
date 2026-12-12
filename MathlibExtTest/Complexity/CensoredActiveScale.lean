/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredActiveScale
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (pt : 0 < t) :
    let report := fun a b u : ℝ => a*u*(1+b*u/2)+3*u^2*a*(1/2+b*u/3)
    report 4 1 t/report 1 4 t=12/5 ↔ t=1/2 := by
  intro R
  have mono : StrictAntiOn (fun x => R 4 1 x/R 1 4 x) (Set.Ioi 0) := by
    intro i hi j hj lt
    have xi : (0 : ℝ) < i := hi; have yj : (0 : ℝ) < j := hj
    have pos (t : ℝ) (p : 0<t) : 0<R 1 4 t := by dsimp [R]; positivity
    apply (div_lt_div_iff₀ (pos j yj) (pos i xi)).mpr
    have u : 0<(j-i)*(1+2*(j+i)+3*i*j) := mul_pos (sub_pos.mpr lt) (by positivity)
    dsimp only [R]; nlinarith only [mul_pos (mul_pos xi yj) u]
  have val : R 4 1 (1/2)/R 1 4 (1/2)=12/5 := by norm_num [R]
  constructor
  · intro eq; exact mono.injOn pt (by norm_num : (1/2:ℝ)∈Set.Ioi 0) (eq.trans val.symm)
  · rintro rfl; exact val
