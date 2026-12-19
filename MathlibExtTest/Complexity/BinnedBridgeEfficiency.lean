/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinnedBridgeEfficiency
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun (_ : Unit) (i : Bool) => if i then (1/4:ℝ) else 3/4
    let q := fun (_ : Unit) (_ : Bool) => (1/2:ℝ)
    let a := fun g i => p g i*q g i; let d := fun g i => q g i+p g i
    (∑ g,∑ i,a g i*d g i*((1/d g i)-(∑ j,a g j)/(∑ j,a g j*d g j))^2)=1/45 := by
  intro p q a d
  have h := (binned_bridge_efficiency p q (by intro g i; cases i <;> norm_num [p])
    (by simp [q]) 1 1 zero_lt_one zero_lt_one).2.2.1
  norm_num [p,q,a,d,Fintype.sum_bool] at h ⊢
