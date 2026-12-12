/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedFlowReverseDivergence
import Mathlib.Tactic

open Finset Real InformationTheory

-- Before enforcing equal margins, geometric symmetrization has total mass 8/9.
-- Its trial certificate gives a strict 1/9 lower bound for every reversible competitor.
example : let P : Fin 2 → Fin 2 → ℝ := ![![2/9,4/9],![1/9,2/9]]
    let D := fun y : Fin 2 → Fin 2 → ℝ => ∑ i,∑ j,
      (y i j*(log (y i j)-log (P i j))-y i j+P i j)
    ∀ y, (∀ i j,0≤y i j ∧ y i j=y j i) → (∀ i,(∑ j,y i j)=1/2) → 1/9<D y := by
  intro P D y sym marg
  have h := fixed_flow_reverse_divergence P (fun _ => 1/2) (fun _ => 1)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [P]) (by intros; norm_num)
    (by norm_num [P,Fin.sum_univ_two])
  let X := fun i j => 1*1*sqrt (P i j*P j i)
  have B : 2*(∑ _i : Fin 2,(1/2:ℝ)*log 1)+1-(∑ i,∑ j,X i j)=1/9 := by
    norm_num [X,P,Fin.sum_univ_two,Real.sqrt_div]
  have opt := (h.1 y ⟨sym,marg⟩).2
  change _≤D y ∧ (D y=_ ↔ y=X) at opt; rw [B] at opt
  refine lt_of_le_of_ne opt.1 ?_; intro tie
  have eq := opt.2.mp tie.symm; rw [eq] at marg
  have bad := marg 0; norm_num [X,P,Fin.sum_univ_two,Real.sqrt_div] at bad
