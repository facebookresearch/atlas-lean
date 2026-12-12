/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AllPairPrecisionBudget
import Mathlib.Tactic

open InformationTheory Finset Real

-- With arm costs nine and four, the variance split 3/5 and 2/5 costs 25;
-- every feasible competing pair needs at least that budget.
example (x y : ℝ) (xp : x ∈ Set.Ioo 0 1) (yp : y ∈ Set.Ioo 0 1) (cap : x+y≤1) :
    25≤9/x+4/y := by
  let a := fun j : Bool => if j then (9:ℝ) else 4
  let X := fun j : Bool => if j then x else y
  have er : (univ.erase true : Finset Bool)={false} := by decide
  have rem : (∑ j∈univ.erase true,a j)=4 := by rw [er]; simp [a]
  have h := (all_pair_precision_budget a (by intro j; cases j <;> norm_num [a])).2.2.2 true
    (by simpa only [rem] using (show (0:ℝ)<4 by norm_num))
    (by simpa only [rem] using (show (4:ℝ)<a true by norm_num [a]))
  have z := h.2.2.2 X ⟨by intro j; cases j <;> simp [X,xp,yp],by
    intro i j ne; cases i <;> cases j <;> simp_all [X,add_comm]⟩
  rw [h.2.1] at z
  simp only [rem] at z
  convert z using 1 <;> norm_num [a,X,Fintype.sum_bool,add_comm]
