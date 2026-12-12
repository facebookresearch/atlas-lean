/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LaplaceSpikeMedianBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let a := fun _ : Unit => log 2; let w := fun _ : Unit => (1:ℝ)
    let med := fun y : ℝ =>
      let U := ∑ i,w i*exp (-|y-a i|); let L := ∑ i,w i*exp (-|y- -a i|)
      U≤L+exp (-|y|) ∧ L≤U+exp (-|y|)
    med 0 ∧ ¬med (log 2) := by
  intro a w med; have p : 0<log 2 := log_pos (by norm_num)
  have z := (laplace_spike_median_band a w () (by intro i; exact p) (by simp [w]) (by simp [a])
    1 zero_lt_one).1
  have eq y : med y ↔ exp (-(log 2))*(exp (2*min |y| (log 2))-1)≤1 := by
    simpa only [med,a,w,Fintype.sum_unique,one_mul,sub_zero] using z y
  rw [eq,eq,abs_zero,min_eq_left p.le,abs_of_pos p,min_self,exp_neg,exp_log (by norm_num : (0:ℝ)<2),
    show 2*log 2=log 2+log 2 by ring,exp_add,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
