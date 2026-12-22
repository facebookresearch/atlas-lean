/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveLabelDiscordAlignment
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two balanced triples allow the orientation of just one triple to be reversed.
example :
    let d := (![1,2,-3,4,5,-9] : Fin 6 → ℚ)
    let z := fun i : Fin 6 => if i.val<3 then d i else -d i
    let L := fun (a : Fin 6 → ℚ) i => 1/6+a i/100
    let R := fun (a : Fin 6 → ℚ) i => 1/6-a i/100
    let O := fun (a : Fin 6 → ℚ) i => let x := L a i; let y := R a i
      (x*(1-y)+y*(1-x),|x*(1-y)-y*(1-x)|)
    (∑ i,L d i)=1 ∧ (∑ i,R d i)=1 ∧ (∑ i,L z i)=1 ∧ (∑ i,R z i)=1 ∧
      (∀ i,0<L d i ∧ 0<R d i ∧ 0<L z i ∧ 0<R z i ∧ |d i|≠0 ∧ L d i+R d i<1 ∧ O d i=O z i) ∧
      Function.Injective (fun i => |d i|) ∧ L d≠L z ∧ R d≠L z := by
  intro d z L R O
  refine ⟨by norm_num [L,d,Fin.sum_univ_succ],by norm_num [R,d,Fin.sum_univ_succ],
    by norm_num [L,d,z,Fin.sum_univ_succ],by norm_num [R,d,z,Fin.sum_univ_succ],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [d,z,L,R,O]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [d]
  · intro e; have h := congrFun e 3; norm_num [d,z,L] at h
  · intro e; have h := congrFun e 0; norm_num [d,z,R,L] at h
