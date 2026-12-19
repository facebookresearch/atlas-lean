/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentParityCurrentAudit
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- A positive stationary pair table on two antipodal pairs. Its row
-- and column totals agree at every state; it is not time-reversible.
example :
    let x : Fin 4 → ℚ := ![1/2,-1/2,1/3,-1/3]
    let u : Fin 4 → ℚ := ![1,-1,0,0]; let v : Fin 4 → ℚ := ![0,0,1,-1]
    let w := fun i j => (2+u i*v j-v i*u j)/32
    let D := fun n m : ℕ => ∑ i,∑ j,(w i j-w j i)*(x i)^n*(x j)^m
    (∀ i,(∑ j,w i j)=1/4 ∧ (∑ j,w j i)=1/4) ∧ (∀ i j,0<w i j) ∧
      D 1 2=0 ∧ D 2 3=0 ∧ D 3 4=0 ∧ D 4 5=0 ∧ D 1 3≠0 := by
  intro x u v w D; refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [w,u,v,Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [w,u,v]
  · norm_num [D,w,u,v,x,Fin.sum_univ_succ]
