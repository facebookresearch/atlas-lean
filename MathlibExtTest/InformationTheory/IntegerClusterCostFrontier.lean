/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntegerClusterCostFrontier
import Mathlib.Tactic

open Finset InformationTheory

-- With setup cost twelve and all other parameters one, mixing subjects of
-- sizes three and four remains optimal only with weights 15/31 and 16/31.
example (x y : ℝ) (mass : x+y=1) :
    31*(x^2*(1+1/3)+y^2*(1+1/4))=20 ↔ x=15/31 ∧ y=16/31 := by
  let n : Fin 2 → ℕ := ![3,4]; let a : Fin 2 → ℝ := ![x,y]
  have law := integer_cluster_cost_frontier 12 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 3 (by decide) (by norm_num) (by norm_num)
  have e := (law.2 n a (by intro i; fin_cases i <;> decide)
    (by simpa [a,Fin.sum_univ_two] using mass)).2
  norm_num [Fin.sum_univ_two,n,a,Fin.forall_fin_two] at e
  convert e using 1; norm_num
