/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Streaming.ThresholdedHeavyCounters

open Cslib.Algorithms.Streaming Finset

-- Total mass 8 and d=3 give a strict threshold of 2. Item 0 occurs twice,
-- contributing six units; the two light items together carry exactly two.
private def f : Fin 3 → ℕ := fun i ↦ if i = 0 then 6 else 1
private def pools : Bool → Finset (Fin 3) := fun b ↦ if b then {0, 2} else {1, 2}
private def updates : List (Fin 3 × ℕ) := [(0, 4), (1, 1), (2, 1), (0, 2)]

example : poolCounters pools updates true = 7 ∧ poolCounters pools updates false = 2 := by
  decide +kernel

example (b : Bool) : 2 < ∑ j ∈ pools b, f j ↔ ∃ j ∈ pools b, 2 < f j :=
  pool_exceeds_iff_heavy f 2 (by decide) (pools b)

-- Singleton rows isolate every outside item. Check that the one-pass counters suffice
-- to report item 0, with no frequency recount.
example (i : Fin 3) : (i = 0) ↔
    ∀ r : Fin 3, i ∈ ({r} : Finset _) →
      2 < poolCounters (fun j : Fin 3 ↦ {j}) updates r := by
  have h := heavy_iff_passes_pools (fun j : Fin 3 ↦ {j}) 3 (by decide) (by
    intro S _ j hj
    exact ⟨j, mem_singleton_self _, disjoint_singleton_left.mpr hj⟩) updates
  let count (j : Fin 3) := (updates.map fun ju ↦ if ju.1 = j then ju.2 else 0).sum
  have h' : 2 < count i ↔ ∀ r : Fin 3, i ∈ ({r} : Finset _) →
      2 < poolCounters (fun j : Fin 3 ↦ {j}) updates r := h (by decide +kernel) i
  have e : ∀ j : Fin 3, j = 0 ↔ 2 < count j := by decide +kernel
  exact (e i).trans h'

-- Dropping the tail-mass hypothesis permits a false positive: three light items,
-- each of weight one, activate a pool even though none is heavy.
example : let g : Fin 3 → ℕ := fun _ ↦ 1
    (2 < ∑ j, g j) ∧ ¬ ∃ j, 2 < g j := by decide +kernel
