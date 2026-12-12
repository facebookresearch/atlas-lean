/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TiedKendallExtremes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Classical in
example :
    let x : Fin 3 → ℤ := ![0,0,1]; let y : Fin 3 → ℤ := ![1,0,0]
    let fine := fun (R : Fin 3 → Fin 3 → Prop) (f : Fin 3 → ℤ) => (∀ i,¬R i i) ∧
      (∀ i j k,R i j → R j k → R i k) ∧ (∀ i j,i≠j → R i j ∨ R j i) ∧ ∀ i j,f i<f j → R i j
    let cost := fun (R S : Fin 3 → Fin 3 → Prop) => ∑ i,∑ j,
      if (R i j ∧ S j i) ∨ (R j i ∧ S i j) then (if i<j then (1:ℝ) else 0) else 0
    ∃ R S T U,fine R x ∧ fine S y ∧ fine T x ∧ fine U y ∧ cost R S=1 ∧ cost T U=3 := by
  classical
  intro x y fine cost
  obtain ⟨R,S,T,U,hr,hs,ht,hu,low,high,_⟩ := tied_kendall_extremes 3 x y
  refine ⟨R,S,T,U,hr,hs,ht,hu,?_,?_⟩
  · dsimp only [cost]; simp_rw [show ∀ i j,(R i j ∧ S j i) ∨ (R j i ∧ S i j) ↔ _ from
      fun i j => Iff.of_eq (congrFun (congrFun low i) j)]; norm_num [x,y,Fin.sum_univ_succ]
  · dsimp only [cost]; simp_rw [show ∀ i j,(T i j ∧ U j i) ∨ (T j i ∧ U i j) ↔ _ from
      fun i j => Iff.of_eq (congrFun (congrFun high i) j)]; norm_num [x,y,Fin.sum_univ_succ]
