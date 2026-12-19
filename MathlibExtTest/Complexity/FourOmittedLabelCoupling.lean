/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourOmittedLabelCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Every pair separately has overlap above one half, but there is no single
-- half-agreement coupling: the atom 1 in row 0 is below the necessary quarter.
example :
    let p := (![![0,1/5,2/5,2/5],![1/3,0,1/3,1/3],![1/3,1/3,0,1/3],
      ![1/3,1/3,1/3,0]] : Fin 4 → Fin 4 → ℚ)
    (∀ i,(∑ j,p i j)=1) ∧ (∀ i j,i≠j → (1/2)<∑ k,min (p i k) (p j k)) ∧ p 0 1<1/4 := by
  intro p; refine ⟨?_,?_,by norm_num [p]⟩
  · intro i; fin_cases i <;> norm_num [p,Fin.sum_univ_four]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [p,Fin.sum_univ_four]
