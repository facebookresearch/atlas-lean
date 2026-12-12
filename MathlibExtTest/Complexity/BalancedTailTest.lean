/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedTailTest
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (w : Fin (n+1) → ℝ) (pw : ∀ i,0<w i) (one : (∑ i,w i)=1) :
    ∃ q : Fin (n+1) → ℝ,(∑ i,q i)=1/2 ∧ ∀ t : ℝ,
      (∑ i,w i*Real.exp (t*(i.val:ℝ)))/2≤∑ i,q i*Real.exp (t*(i.val:ℝ)) := by
  obtain ⟨q,ok,_,_,_,_,_,tilt⟩ := balanced_tail_test n w pw one (1/2) ⟨by norm_num,by norm_num⟩
  refine ⟨q,ok.2.1,?_⟩; intro t
  have z : 0<∑ i,w i*Real.exp (t*(i.val:ℝ)) := sum_pos (fun i _ => mul_pos (pw i) (Real.exp_pos _)) univ_nonempty
  have e := (le_div_iff₀ z).mp (tilt t).1; linarith only [e]
