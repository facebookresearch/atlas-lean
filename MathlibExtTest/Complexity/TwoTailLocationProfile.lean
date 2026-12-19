/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoTailLocationProfile
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let y := fun i : Bool => if i then (2:ℝ) else -1
    let L := fun t => ∑ i : Bool,(1/2:ℝ)*max 0 (t-y i)
    let R := fun t => ∑ i : Bool,(1/2:ℝ)*max 0 (y i-t)
    let V := fun t => 1+log ((sqrt (L t)+sqrt (R t))^2)
    min (V 0) (V 1)<V (1/2) := by
  intro y L R V
  exact (two_tail_location_profile (fun _ : Bool => 1/2) y (by simp)).2 0 1 zero_lt_one
    (fun i => by cases i <;> norm_num [y]) ⟨false,by norm_num [y]⟩ ⟨true,by norm_num [y]⟩
    (1/2) (by constructor <;> norm_num)
