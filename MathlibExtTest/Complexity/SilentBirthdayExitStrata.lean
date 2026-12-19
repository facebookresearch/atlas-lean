/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SilentBirthdayExitStrata
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate silent exits at the first, second and third draw, enforcing
-- every previous label's continuation AND the absence of a repeat.
-- The first two labels have equal continued masses despite unequal rates.
example :
    let exits := fun (p c : Fin 3 → ℚ) =>
      (∑ j,p j*(1-c j), ∑ i,∑ j,if i=j then 0 else p i*c i*p j*(1-c j),
        ∑ i,∑ j,∑ k,if i=j ∨ i=k ∨ j=k then 0 else p i*c i*p j*c j*p k*(1-c k))
    let p : Fin 3 → ℚ := ![1/4,3/8,3/8]; let c : Fin 3 → ℚ := ![1/2,1/3,2/3]
    let q : Fin 3 → ℚ := ![1/8,1/2,3/8]; let C : Fin 3 → ℚ := ![1,1/4,2/3]
    exits p c=exits q C ∧ p 0*(1-c 0)≠q 0*(1-C 0) := by
  norm_num [Fin.sum_univ_succ]
