/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StaggeredPairResolution
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- On six sites the fine laws are disjoint, yet every bin in both actual scans
-- has mass discrepancy at most a sixth.
example :
    let a : Fin 6 → ℝ := ![1/6,0,1/2,0,1/3,0]
    let b : Fin 6 → ℝ := ![0,1/3,0,1/2,0,1/6]
    (∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧ (∑ i,|a i-b i|)/2=1 ∧
      (∀ i : Fin 5,|(a i.castSucc+a i.succ)-(b i.castSucc+b i.succ)|=1/6 ∨
        (a i.castSucc+a i.succ)=(b i.castSucc+b i.succ)) ∧
        |a 0-b 0|=1/6 ∧ |a 5-b 5|=1/6 := by
  intro a b; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro i; fin_cases i <;> norm_num [a,b]) |
    norm_num [a,b,Fin.sum_univ_succ]
