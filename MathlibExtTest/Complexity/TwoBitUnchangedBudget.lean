/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoBitUnchangedBudget
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let E := fun r (f : ℝ → ℝ) => ((1+r)*f 1+(1-r)*f (-1))/2
    let f := fun a b : ℝ => 3*a+4*a*b
    let K := fun r s => E 0 fun a => E 0 fun b => E r fun x => E s fun y => f a b*f (a*x) (b*y)
    ∀ r∈Set.Icc (0:ℝ) 1,∀ s∈Set.Icc (0:ℝ) 1,(1+r)*(1+s)=2 → K r s≤9 ∧ (K r s=9 ↔ r=1 ∧ s=0) := by
  intro E f K r hr s hs z
  have h := (two_bit_unchanged_budget 3 0 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2 r hr s hs z
  have sq : 2≤Real.sqrt (32/7:ℝ) := by nlinarith only [Real.sq_sqrt (by norm_num : 0≤(32/7:ℝ)),Real.sqrt_nonneg (32/7)]
  have div : 2≤Real.sqrt 32/Real.sqrt 7 := by simpa [Real.sqrt_div (by norm_num : (0:ℝ)≤32)] using sq
  norm_num [E,f,K,min_eq_left div] at h ⊢; exact h
