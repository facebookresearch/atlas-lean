/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedRankCutEmptyFiber
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate unconditioned presence tickets, including empty rosters,
-- and then normalize by the true nonempty probability in each model.
example :
    let tickets := fun (abs den : Fin 3 → ℕ) (m : Fin 8) => ∏ j : Fin 3,
      if m.val.testBit j.val then den j-abs j else abs j
    let first := fun (n i : ℕ) => n.testBit i && (List.range i).all (fun j => !(n.testBit j))
    let last := fun (n i : ℕ) => n.testBit i && (List.range 3).all (fun j => decide (j ≤ i) || !(n.testBit j))
    let tally := fun a b w v (i : ℕ) => ∑ n : Fin 8,tickets a b n*
      ((if first n.val i then w else 0)+(if last n.val i then v-w else 0))
    let A := tally ![1,2,1] ![2,5,2]; let B := tally ![2,9,2] ![3,14,3]
    ∀ i : Fin 3,A 13 20 i.val*(4*90)=B 3 4 i.val*(20*18) ∧
      A 7 20 i.val*(4*90)=B 1 4 i.val*(20*18) := by
  intro tickets first last tally A B i; fin_cases i <;> decide
