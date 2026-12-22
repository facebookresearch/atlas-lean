/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedScoreEntropyCeiling
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (B : ℝ) (hb : 0 < B) :
    let p := fun b : Bool => if b then (exp 1)⁻¹ else 1-(exp 1)⁻¹
    let x := fun b : Bool => if b then B else 0
    (∑ b,p b*(x b*log (x b)))-(∑ b,p b*x b)*log (∑ b,p b*x b) = B/exp 1 := by
  intro p x
  have m : (∑ b,p b*x b)=B/exp 1 := by rw [Fintype.sum_bool]; simp [p,x,div_eq_mul_inv,mul_comm]
  have hp : ∀ b, 0 ≤ p b := by
    intro b; cases b
    · simp [p]; exact inv_le_one_of_one_le₀ (one_le_exp (by norm_num))
    · simp [p,(exp_pos 1).le]
  have mass : (∑ b,p b)=1 := by rw [Fintype.sum_bool]; simp [p]
  have ran : ∀ b, x b ∈ Set.Icc (0:ℝ) B := by intro b; cases b <;> simp [x,hb.le]
  have h := bounded_score_entropy_ceiling p x B hp mass hb ran (m ▸ div_pos hb (exp_pos _))
  apply h.2.2.2.1.mpr; refine ⟨m,?_⟩; intro b _; cases b <;> simp [x]
