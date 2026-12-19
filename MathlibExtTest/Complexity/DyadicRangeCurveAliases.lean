/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DyadicRangeCurveAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute expectations on actual mass functions, including all 27 three-draw
-- outcomes. The two laws are neither equal nor reflections, with different means.
example :
    let p := (![6,1,9] : Fin 3 → ℚ); let q := (![7,3,6] : Fin 3 → ℚ)
    let mean := fun (p : Fin 3 → ℚ) => ∑ i,p i*i.val/16
    let range3 := fun (p : Fin 3 → ℚ) => ∑ i,∑ j,∑ k,p i*p j*p k*
      ((max (max i.val j.val) k.val:ℕ)-(min (min i.val j.val) k.val):ℚ)/16^3
    mean p=19/16 ∧ mean q=15/16 ∧ range3 p=range3 q := by
  intro p q mean range3; norm_num [p,q,mean,range3,Fin.sum_univ_three]
