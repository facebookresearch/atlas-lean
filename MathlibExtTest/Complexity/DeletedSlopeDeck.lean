/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletedSlopeDeck
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let w := fun _ : Fin 4 => (1/4:ℝ); let x : Fin 4 → ℝ := ![0,1,1,2]
    let y : Fin 4 → ℝ := ![1,3,-1,1]; let z : Fin 4 → ℝ := fun _ => 1
    let L := fun (f : Fin 4 → ℝ) i => ∑ j∈univ.erase i,w j*f j
    let N := fun f i => (∑ j∈univ.erase i,w j)*L (fun j => x j*f j) i-L x i*L f i
    (∀ i,N y i/N x i=N z i/N x i) ∧ ¬∃ c : ℝ,∀ i,y i=z i+c := by
  intro w x y z L N
  have pos : ∀ i,0<N x i := by intro i; fin_cases i <;> norm_num [N,L,w,x,Fin.sum_univ_succ]
  have h := deleted_slope_deck w x y z (by intro i; norm_num [w])
    (by norm_num [w,Fin.sum_univ_succ]) (by decide) pos
  refine ⟨congrFun (h.1.mpr ?_),?_⟩
  · intro i ne; fin_cases i <;> norm_num [w,x,y,z,Fin.sum_univ_succ] at *
  · rintro ⟨c,v⟩; have a := v 0; have b := v 1; norm_num [y,z] at a b; linarith only [a,b]
