/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PosteriorPairCollisionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := (![1,2,3] : Fin 3 → ℝ)
    let r := fun (k : ℝ) (j : Fin 3) => ∑ i,let x := p i+if i=j then k else 0
      (x/(6+k))*((x+1)/(6+k+1))
    r 1 0=3/7 ∧ r 1 2=1/2 ∧ r 2 0=5/12 ∧ r 2 2=19/36 ∧
      (r 2 2-r 2 0)/(r 1 2-r 1 0)=14/9 := by
  intro p r; norm_num [r,p,Fin.sum_univ_succ,Matrix.cons_val_succ]
