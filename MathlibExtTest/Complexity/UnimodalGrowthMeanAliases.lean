/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnimodalGrowthMeanAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let h : Fin 4 → ℝ := ![3,1,1,1]; let L : Fin 4 → ℕ := ![2,1,0,0]
    let M : Fin 4 → ℕ := ![1,1,1,0]
    let mu := fun l : Fin 4 → ℕ => ∑ i,h i*(∑ z∈Ico (l i) (l i+i.val+1),(z:ℝ))
    L≠M ∧ mu L=mu M := by
  intro h L M mu
  have z := unimodal_growth_mean_aliases 3 h (by intro i; fin_cases i <;> norm_num [h]) L M
    (by decide) (by decide)
  refine ⟨fun eq => ?_,z.2.2.1.mpr ?_⟩
  · have e := congrFun eq 0; norm_num [L,M] at e
  · norm_num [L,M,h,Fin.sum_univ_succ]
