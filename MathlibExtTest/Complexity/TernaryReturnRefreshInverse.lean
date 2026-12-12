/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryReturnRefreshInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (S P : Fin 3 → ℝ) (pS : ∀ i,0<S i) (pP : ∀ i,0<P i) :
    let K := fun (i j : Fin 3) => (if i=j then 1-S i else 0)+S i*P j
    (∀ i,K i i=(![3/4,1/2,13/18] : Fin 3 → ℝ) i ∧ (∑ j,K i j*K j i)=
      (![23/36,47/144,89/162] : Fin 3 → ℝ) i) →
      S=![1/2,3/4,1/3] ∧ P=![1/2,1/3,1/6] := by
  intro K obs; let s : Fin 3 → ℝ := ![1/2,3/4,1/3]; let p : Fin 3 → ℝ := ![1/2,1/3,1/6]
  apply (ternary_return_refresh_inverse S P s p pS pP
    (by intro i; fin_cases i <;> norm_num [s]) (by intro i; fin_cases i <;> norm_num [p])).mp
  intro i; obtain ⟨a,b⟩ := obs i
  exact ⟨a.trans (by fin_cases i <;> norm_num [s,p]),b.trans (by fin_cases i <;> norm_num [s,p,Fin.sum_univ_succ])⟩
