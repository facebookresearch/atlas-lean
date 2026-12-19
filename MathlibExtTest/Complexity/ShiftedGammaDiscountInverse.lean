/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShiftedGammaDiscountInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m b k : ℝ) (pb : 0<b) (pk : 0<k) :
    let L := fun t : ℝ => Real.exp (-m*t)*(1+b*t)^(-k)
    L 1=1/8 → L 2=1/36 → L 3=1/128 → m=Real.log 2 ∧ b=1 ∧ k=2 := by
  intro L a d c
  have e (j : ℕ) : Real.exp (-Real.log 2*(j:ℝ))=(1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,ih,pow_succ,Real.exp_neg,Real.exp_log (by norm_num)]
      ring
  have h := shifted_gamma_discount_inverse m b k (Real.log 2) 1 2 1 2 3 pb (by norm_num) pk
    (by norm_num) (by norm_num) (by norm_num)
  apply h.mp; refine ⟨a.trans ?_,d.trans ?_,c.trans ?_⟩
  · norm_num [Real.rpow_neg,Real.exp_neg,Real.exp_log]
  · have z := e 2; norm_num at z; norm_num [Real.rpow_neg,z]
  · have z := e 3; norm_num at z; norm_num [Real.rpow_neg,z]
