/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedBurstReserveLadder
import Mathlib.Tactic

open Finset

-- A 3-bit fair ticket gives a geometric burst up to the largest
-- reserve in these two allocations. Count actual overflowing queues.
example :
    let yes := fun (rank level : ℕ) => decide (rank%(2^level)=0)
    let loss := fun (k : Fin 3 → ℕ) (i j l : ℕ) =>
      let tickets : Fin 3 → ℕ := ![i,j,l]
      decide (2≤∑ s : Fin 3,if yes (tickets s) (k s) then 1 else (0:ℕ))
    let shared := fun k => ((range 8).filter fun i => loss k i i i).card
    let independent := fun k => ∑ i∈range 8,∑ j∈range 8,∑ l∈range 8,if loss k i j l then 1 else (0:ℕ)
    let bill := fun r k => r*64*shared k+independent k
    let a : Fin 3 → ℕ := ![2,2,2]; let b : Fin 3 → ℕ := ![0,3,3]
    bill 0 a<bill 0 b ∧ bill 2 b<bill 2 a := by decide
