/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReversedMallowsPositionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let z : Fin 6 → ℚ := ![1,1/2,1/2,1/4,1/4,1/8]
    let w := fun i : Fin 6 => (3/4)*z i+(1/4)*z (Fin.last 5-i)
    let n := ∑ j,w j
    (w 0+w 5)/n=3/7 ∧ (w 0+w 1)/n=13/28 ∧ (w 4+w 5)/n=1/4 := by
  intro z w n; norm_num [n,w,z,Fin.sum_univ_succ,Fin.last,Fin.sub_def]
