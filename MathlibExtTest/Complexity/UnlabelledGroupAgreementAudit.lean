/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnlabelledGroupAgreementAudit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- These two distinct source pairs give the same actual sign-cell probabilities
-- after erasure, but an un-erased within-group cell would distinguish them.
example :
    let w : Fin 3 → ℚ := ![1/2,1/3,1/6]
    let coin := fun (x : ℚ) (b : Bool) => if b then (1+x)/2 else (1-x)/2
    let K := fun (x : Fin 3 → ℚ) (i j : Fin 3) (s t : Bool) => w i*w j*
      (coin (x i) s*coin (x j) t+coin (-x i) s*coin (-x j) t)/2
    let a : Fin 3 → ℚ := ![1/4,1/2,0]; let b : Fin 3 → ℚ := ![1/3,3/8,0]
    (∀ i j,i≠j → ∀ s t,K a i j s t=K b i j s t) ∧
      (∑ i,∑ t : Bool,K a i i t t)=(∑ i,∑ t : Bool,K b i i t t) ∧ K a 0 0 true true≠K b 0 0 true true := by
  intro w coin K a b; constructor
  · intro i j ne s t; fin_cases i <;> fin_cases j <;> first | contradiction |
      (cases s <;> cases t <;> norm_num [w,coin,K,a,b])
  · norm_num [w,coin,K,a,b,Fin.sum_univ_three,Fintype.sum_bool]
