/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DistinctJumpPrefixInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example :
    let a := fun j : ℕ => if j=0 then (2:ℝ) else if j=1 then 3 else 5
    let b := fun j : ℕ => if j=2 then 0 else a j
    let Q := fun (v : ℕ → ℝ) => ∏ i∈range 3,(1+C (v i)*X^(i+1) : ℝ[X])
    (∀ j≤2,(Q a).coeff j=(Q b).coeff j) ∧ ¬∀ j≤3,(Q a).coeff j=(Q b).coeff j := by
  intro a b Q
  have z k (hk : k≤3) := (distinct_jump_prefix_inverse 3 k hk a b 1 1 zero_lt_one zero_lt_one).2
  have const v : (Q v).coeff 0=1 := by
    simp [Q,Finset.prod_range_succ,Polynomial.mul_coeff_zero]
  have equiv k (hk : k≤3) : (∀ j≤k,(Q a).coeff j=(Q b).coeff j) ↔ ∀ i<k,a i=b i := by
    simpa only [Q,map_one,one_mul,const,div_one] using z k hk
  refine ⟨(equiv 2 (by decide)).mpr ?_,fun h => ?_⟩
  · intro i hi; simp [b,show i≠2 by omega]
  · have diff := (equiv 3 le_rfl).mp h 2 (by decide); norm_num [a,b] at diff
