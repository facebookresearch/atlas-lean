/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SerialWaitMeanMode
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example (t : ℝ) (pt : 0 ≤ t) :
    let f := fun t : ℝ => exp (-t/2)*(1-exp (-t/2))
    f t≤1/4 ∧ (f t=1/4 ↔ t=2*log 2) := by
  intro f; have u := (serial_wait_mean_mode 3 (by norm_num)).1 (log 2) (log_pos (by norm_num)) t pt
  have e : exp (log 2)=2 := exp_log (by norm_num)
  have s : sinh (log 2)=3/4 := by rw [sinh_eq,exp_neg,e]; norm_num
  have peak : f (2*log 2)=1/4 := by
    dsimp [f]; rw [show -(2*log 2)/2= -log 2 by ring,exp_neg,e]; norm_num
  have m : 3*log 2/(2*sinh (log 2))=2*log 2 := by rw [s]; ring
  have K : (exp (log 2)-exp (-log 2))/3=1/2 := by rw [exp_neg,e]; norm_num
  dsimp only at u; rw [m,K,e] at u
  have eq x : exp (-(1/2*x)/(2-1))*(1-exp (-(1/2*x)))=f x := by dsimp only [f]; ring_nf
  rw [eq,eq,peak] at u; exact u
