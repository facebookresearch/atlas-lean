/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RetryOrderOptimality
import Mathlib.Tactic

open InformationTheory

-- The more costly retry comes first: expected cost 9/4 versus 5/2 in reverse order.
example (ys : List Bool) (h : [true, false].Perm ys) :
    let p := fun b : Bool => if b then (3/4:ℝ) else 1/4
    let c := fun b : Bool => if b then (2:ℝ) else 1
    9/4 ≤ ys.foldr (fun a z => c a + (1-p a)*z) 0 ∧
      (ys.map (fun a => 1-p a)).prod = 3/16 := by
  intro p c
  have h₁ := retry_order_optimality p c (by intro b; cases b <;> norm_num [p])
  have sorted : [true,false].Pairwise (fun a b => c a*p b ≤ c b*p a) := by
    norm_num [List.pairwise_cons,c,p]
  have opt := h₁.2 [true,false] ys sorted h
  constructor
  · convert opt.1 using 1; norm_num [c,p,List.foldr]
  · convert opt.2.symm using 1; norm_num [p]
