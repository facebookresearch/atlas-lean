/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CorrelationPoolExitLevels
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let u : Fin 3 → ℝ := ![1,2,4]
    ∃ Y : Fin 3 → ℝ,(∑ i,u i*Y i)=1 ∧ Y 0=0 ∧ 0<Y 1 ∧ 0<Y 2 := by
  intro u
  obtain ⟨z,_,_,norm,support,_,_⟩ := correlation_pool_exit_levels 0 u
    (fun i => by fin_cases i <;> norm_num [u]) (1/3) (by constructor <;> norm_num)
  refine ⟨_,norm,?_,(support 1).mpr (by norm_num [u,Fin.sum_univ_succ]),
    (support 2).mpr (by norm_num [u,Fin.sum_univ_succ])⟩
  have notPos := (support 0).not.mpr (by norm_num [u,Fin.sum_univ_succ])
  apply le_antisymm (le_of_not_gt notPos); apply div_nonneg (le_max_left ..)
  apply sum_nonneg; intro i _; exact mul_nonneg (by fin_cases i <;> norm_num [u]) (le_max_left ..)
