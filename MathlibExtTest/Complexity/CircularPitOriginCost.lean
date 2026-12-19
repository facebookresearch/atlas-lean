/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CircularPitOriginCost
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let q := fun _ : ℕ => (1/3:ℝ); let p := fun i : ℕ => if i=1 then (1:ℝ) else 0
    let d := fun j => ∑ i∈range j,(p i-q i)
    let x := fun i (t : ℝ) => (1-t)*d i+t*d (i+1)
    let J := fun c : ℝ => ∑ i∈range 3,q i*(∫ t : ℝ in (0:ℝ)..1,(x i t-c)^2)
    J (d 1)-J (d 0)=1/9 := by
  intro q p d x J
  have h := (circular_pit_origin_cost 3 p q (by norm_num [p,sum_range_succ])
    (by norm_num [q,sum_range_succ])).2.2.1
  have a := h (d 1); have b := h (d 0)
  change J (d 1)=J _+_ at a; change J (d 0)=J _+_ at b
  norm_num [d,q,p,sum_range_succ] at a b ⊢; linarith only [a,b]
