/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeLabelJumpInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 3 → ℝ) (hp : ∀ i,0<p i) (sum : (∑ i,p i)=1)
    (freq : ∀ i,p i*((∑ j,p j)-p i)/(∑ j,p j*((∑ k,p k)-p j))=
      (![9/22,4/11,5/22] : Fin 3 → ℝ) i) : p 0=1/2 ∧ p 2=1/6 := by
  let w : Fin 3 → ℝ := ![9/22,4/11,5/22]
  have z := (three_label_jump_inverse w (by norm_num [w,Fin.sum_univ_succ])).2.2 p ⟨hp,sum,freq⟩
  have a := congrFun z 0; have b := congrFun z 2
  norm_num [w,Fin.sum_univ_succ] at a b; exact ⟨a,b⟩
