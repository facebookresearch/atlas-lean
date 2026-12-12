/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CopiedWeibullRatioInverse
import Mathlib.Tactic

open InformationTheory

-- Readings of 1/2 and 3/10 force multiplier 2 and fresh fraction 3/4.
example (q f : ℝ) (hi : 1<q) (fp : 0<f) (fu : f≤1)
    (one : 2*f/(1+q)=1/2) (two : 2*f/(1+q^2)=3/10) : q=2 ∧ f=3/4 := by
  have h := copied_weibull_ratio_inverse (1/2) (3/10) (by norm_num) (by norm_num) (by norm_num)
  have qp := zero_lt_one.trans hi
  have both := ((h.2.2.1 q f).mp ⟨hi,fp,fu,(h.1 q qp f).trans one,
    (h.1 _ (sq_pos_of_pos qp) f).trans two⟩).2
  norm_num [Real.sqrt_div] at both
  exact both
