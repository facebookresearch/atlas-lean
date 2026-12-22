/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuantileLevelMinimaxRegret
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let w : Fin 3 → ℝ := ![1/5,3/10,1/2]; let y : Fin 3 → ℝ := ![0,1,5]
    let L := fun t x : ℝ => (∑ i,w i*max (x-y i) 0)-t*x
    ∀ x,(∀ t∈Set.Icc (1/10:ℝ) (4/5),∀ z,L t x-L t z≤51/70) ↔ x=18/7 := by
  intro w y L
  have h := quantile_level_minimax_regret w y (by intro i; fin_cases i <;> norm_num [w])
    (1/10) (4/5) 0 5 (by norm_num) (by norm_num)
    (by norm_num [w,y,Fin.sum_univ_succ]) (by norm_num [w,y,Fin.sum_univ_succ])
    (by norm_num [w,y,Fin.sum_univ_succ]) (by norm_num [w,y,Fin.sum_univ_succ])
  have e : (L (1/10) 0-L (4/5) 5)/(4/5-1/10)=18/7 := by norm_num [L,w,y,Fin.sum_univ_succ]
  have v : L (1/10) (18/7)-L (1/10) 0=51/70 := by norm_num [L,w,y,Fin.sum_univ_succ]
  intro x; rw [←v,←e]; exact h.2.2.2.2 x
