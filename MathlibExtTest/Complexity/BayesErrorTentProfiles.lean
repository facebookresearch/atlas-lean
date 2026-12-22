/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BayesErrorTentProfiles
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two separated windows give opposite testing advantages at two prior odds, while
-- the endpoints and the gap are blind. All entries below are unnormalized masses.
example :
    let base := (![2,4,2,2,4,2] : Fin 6 → ℚ); let alt := (![3,2,3,1,6,1] : Fin 6 → ℚ)
    let odds := (![1,2,3,4,5,6] : Fin 6 → ℚ)
    let gap := fun t : ℚ => ∑ i,(base i-alt i)*min t (odds i)
    (∑ i,base i)=(∑ i,alt i) ∧ (∑ i,base i*odds i)=(∑ i,alt i*odds i) ∧
      gap 2=1 ∧ gap 5= -1 ∧ gap (7/2)=0 ∧ gap 6=0 := by
  intro base alt odds gap; norm_num [base,alt,odds,gap,Fin.sum_univ_succ]
