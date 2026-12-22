/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniversalModeChannel
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let K := fun i j : Fin 3 => if j=i+1 then (1:ℝ) else 0
    (∀ j,(∑ i,K i j)=1) ∧ ¬∀ p : Fin 3 → ℝ,(∀ i,0<p i) → ∀ j,(∀ i,i≠j → p i<p j) →
      ∀ i,i≠j → (∑ k,p k*K k i)<∑ k,p k*K k j := by
  intro K; constructor
  · intro j; fin_cases j <;> rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] <;> norm_num [K]
  · have h := universal_mode_channel 0 K (by intro i j; dsimp [K]; split_ifs <;> norm_num)
      (by intro i; fin_cases i <;> norm_num [K,Fin.sum_univ_succ])
    intro u; obtain ⟨r,_,eq⟩ := h.mp u
    have v := eq 0 1; have w := eq 0 2; norm_num [K] at v w; linarith only [v,w]
