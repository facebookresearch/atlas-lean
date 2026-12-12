/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoBlockCollisionScale
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let σ := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
    let p : Fin 4 → ℝ := ![1/8,1/8,1/2,1/4]; let q : Fin 4 → ℝ := ![1/3,1/6,1/6,1/3]
    let P : Fin 4 → ℝ := ![1/4,1/4,1/3,1/6]; let Q : Fin 4 → ℝ := ![1/6,1/12,1/4,1/2]
    let H := fun (p q : Fin 4 → ℝ) i => p i*q (σ i)/(∑ j,p j*q (σ j))
    P≠p ∧ P≠q ∧ (∀ i,p i*q i=P i*Q i) ∧ H p q=H P Q := by
  intro σ p q P Q H; let U : Finset (Fin 4) := {0,1}
  have th := two_block_collision_scale σ U 0 2 (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩)
    p q P Q (by intro i; fin_cases i <;> norm_num [p]) (by intro i; fin_cases i <;> norm_num [q])
    (by intro i; fin_cases i <;> norm_num [P]) (by intro i; fin_cases i <;> norm_num [Q])
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [q,Fin.sum_univ_succ])
    (by norm_num [P,Fin.sum_univ_succ]) (by norm_num [Q,Fin.sum_univ_succ])
  refine ⟨fun e => ?_,fun e => ?_,th.mpr (Or.inr ⟨?_,?_⟩)⟩
  · have z := congrFun e 0; norm_num [p,P] at z
  · have z := congrFun e 0; norm_num [q,P] at z
  · intro i; fin_cases i <;> norm_num [U,p,q,P,Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [U,p,q,Q,Fin.sum_univ_succ]
