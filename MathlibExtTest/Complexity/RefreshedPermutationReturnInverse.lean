/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RefreshedPermutationReturnInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two fixed points plus a transposition, versus three fixed points plus a
-- transposition. At every lag the two physical stationary return readings agree.
example (k : ℕ) (r : ℚ) :
    let p := (![1/4,1/4,1/4,1/4] : Fin 4 → ℚ)
    let q := (![1/3,1/12,1/12,1/4,1/4] : Fin 5 → ℚ)
    let A := ∑ i,p i*(r^k*(if i.val<2 ∨ Even k then 1 else 0)+(1-r^k)*p i)
    let B := ∑ i,q i*(r^k*(if i.val<3 ∨ Even k then 1 else 0)+(1-r^k)*q i)
    (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ A=B := by
  intro p q A B; by_cases h : Even k <;> norm_num [p,q,A,B,h,Fin.sum_univ_succ] <;> ring
