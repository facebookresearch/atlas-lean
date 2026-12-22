/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StateRefreshSquareClosure
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p : Fin 3 → ℝ := ![1/2,1/4,1/4]; let s : Fin 3 → ℝ := ![1/10,3/4,3/4]
    let K := fun (u v : Fin 3 → ℝ) i j => (if i=j then v i else 0)+(1-v i)*u j
    ¬∃ a b,(∀ i,0<a i) ∧ (∑ i,a i)=1 ∧ (∀ i,b i∈Set.Ico (0:ℝ) 1) ∧
      K a b=(fun i j => ∑ l,K p s i l*K p s l j) := by
  intro p s K all
  have z := (state_refresh_square_closure p s 0 1 2 (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> norm_num [p]) (by norm_num [p,Fin.sum_univ_succ])
    (by intro i; fin_cases i <;> constructor <;> norm_num [s]) (3/4) (by norm_num [s])
    (by intro i hi; fin_cases i <;> simp_all [s])).1.mp all
  norm_num [p,s,Fin.sum_univ_succ] at z
