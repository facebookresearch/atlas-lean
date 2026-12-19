/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveLevelTripleBalance
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At an interior marginal the variance minimum is positive, not merely a
-- consequence of integrality of a fixed sum. A constructive law uses a fair
-- overall sign and a uniform cyclic rotation. Check every marginal and cost.
example :
    let w : Fin 3 → ℚ := ![1/6,1/6,2/3]
    let x : Fin 3 → Fin 3 → ℤ := ![![-2,2,0],![2,-2,1],![1,1,-2]]
    let y := fun k i (b : Bool) (j : Fin 3) => (if b then 1 else -1)*x k (i+j)
    let freq := fun j (z : ℤ) => ∑ k,∑ i : Fin 3,∑ b : Bool,if y k i b j=z then w k/6 else 0
    (∀ j,freq j 1=1/4 ∧ freq j (-1)=1/4 ∧ freq j 2=2/9 ∧ freq j (-2)=2/9) ∧
      (∑ k,∑ i : Fin 3,∑ b : Bool,w k/6*((∑ j,y k i b j:ℤ):ℚ)^2)=1/6 := by
  intro w x y freq; constructor
  · intro j; fin_cases j <;> norm_num [freq,y,w,x,Fin.sum_univ_three,Fintype.sum_bool]
  · norm_num [y,w,x,Fin.sum_univ_three,Fintype.sum_bool]

-- For an arbitrary input triple, symmetrizing always gives its magnitude
-- count divided by six as each positive signed marginal. This connects the
-- count coordinates in the frontier to actual equal symmetric marginals.
example (u : Fin 3 → ℤ) (k : ℤ) (pk : 0<k) (j : Fin 3) :
    (∑ i : Fin 3,((if u (i+j)=k then 1 else 0)+(if -u (i+j)=k then 1 else 0):ℤ))=
      ∑ i,if |u i|=k then (1:ℤ) else 0 := by
  have id i : ((if u i=k then 1 else 0)+(if -u i=k then 1 else 0):ℤ)=
      if |u i|=k then 1 else 0 := by
    rcases le_or_gt 0 (u i) with h|h
    · rw [abs_of_nonneg h]; split_ifs <;> omega
    · rw [abs_of_neg h]; split_ifs <;> omega
  simp_rw [id]; exact Equiv.sum_comp (Equiv.addRight j) (fun i => if |u i|=k then (1:ℤ) else 0)
