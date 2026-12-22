/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReverseScanRetentionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : ℕ → ℝ) (hp : ∀ i<2,p i∈Set.Ioo (0:ℝ) 1) :
    let a := fun i : ℕ => if i=0 then (2/3:ℝ) else 1/3
    let D := fun k => ∏ i∈range k,(1-p i)
    let R := 1-D 2
    (∀ i<2,D i*p i/R=a i) → p 0*(1-p 1)/R=1/3 → R=3/4 ∧ p 0=1/2 ∧ p 1=1/2 := by
  intro a D R forward back
  have h := (reverse_scan_retention_inverse 0 a (by intro i _; dsimp [a]; split_ifs <;> norm_num)
    (by norm_num [a,sum_range_succ]) (by norm_num [a]) (1/3)).2.2 p ⟨hp,forward⟩
    (by simpa only [zero_add,prod_range_one] using back)
  have zero := h.2 0 (by decide); have one := h.2 1 (by decide)
  refine ⟨?_,?_,?_⟩
  · convert h.1 using 1; norm_num [a]
  · norm_num [a] at zero; exact zero
  · norm_num [a,sum_range_succ] at one; exact one
