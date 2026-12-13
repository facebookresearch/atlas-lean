/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentPeriodWaitPrefix
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate actual starting residues and skip counts for periods 3
-- and 4. Their positive phase distributions differ and neither clock
-- is geometric at every tick, yet the first five raw bins agree.
example :
    let bin := fun {n : ℕ} (phase : Fin n → ℚ) (r : ℚ) t => ∑ i,∑ j ∈ range 3,
      if i.val+j*n=t then phase i*(1-r)*r^j else 0
    let p : Fin 3 → ℚ := ![12/27,8/27,7/27]
    let q : Fin 4 → ℚ := ![12/30,8/30,7/30,3/30]
    (∀ t : Fin 5,bin p (1/4) t.val=bin q (1/6) t.val) ∧ bin p (1/4) 5≠bin q (1/6) 5 := by
  intro bin p q; constructor
  · intro t; fin_cases t <;> norm_num [bin,p,q,Fin.sum_univ_succ,sum_range_succ]
  · norm_num [bin,p,q,Fin.sum_univ_succ,sum_range_succ]
