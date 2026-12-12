/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.WorkingSetDistance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests at cache-capacity boundaries and of the exact weighted miss-curve identity. -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.Tests

open Cslib.Algorithms.Lean.Online.Paging

private abbrev trace : List (Fin 3) := [0, 1, 1, 2, 0, 2]

-- Duplicate requests to key 1 do not inflate the distance from the last 0.
-- Rank 2 is a miss in a two-entry cache and a hit in a three-entry cache.
example :
    let h : List (Fin 3) := [0, 1, 1, 2]
    workingSetNumber h 0 = 2 ∧ 0 ∉ lruCache 2 [] h ∧ 0 ∈ lruCache 3 [] h := by decide

-- The finite cold sentinel gives the threshold equivalence only through capacity n.
example : workingSetNumber ([0, 1] : List (Fin 3)) 2 < 4 ∧
    (2 : Fin 3) ∉ lruCache 4 [] [0, 1] := by decide

example : lruMisses 1 [] trace = 5 ∧ lruMisses 2 [] trace = 4 ∧ lruMisses 3 [] trace = 3 := by
  decide

-- Costs for this same trace: three cold accesses, one immediate reuse, one distance-2
-- reuse and one distance-1 reuse. Recover the same charge from the three LRU miss counts.
example : ((dynamicFingerWorkingSetBounds 3).val trace).2 =
    3 + Real.logb 2 3 + 3 * Real.logb 2 5 := by
  rw [workingSetBound_eq_weighted_lruMisses]
  rw [show Finset.range 3 = {0, 1, 2} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ {1, 2}),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ {2}), Finset.sum_singleton]
  norm_num [show lruMisses 1 [] trace = 5 by decide, show lruMisses 2 [] trace = 4 by decide,
    show lruMisses 3 [] trace = 3 by decide, show trace.length = 6 by decide]
  have four : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2^(2 : ℕ) by norm_num, Real.logb_pow]; norm_num
  rw [four]; ring

-- Adjacent-rank distance two contributes log₂ 4 once, not an extra initial charge.
example : ((dynamicFingerWorkingSetBounds 3).val [0, 2]).1 = 2 := by
  rw [((dynamicFingerWorkingSetBounds 3).property _).1]
  change Real.logb 2 ((Nat.dist 2 0 : ℝ) + 2) + 0 = 2
  rw [add_zero, show (Nat.dist 2 0 : ℝ) + 2 = 2^(2 : ℕ) by norm_num [Nat.dist], Real.logb_pow]
  norm_num

example : ((dynamicFingerWorkingSetBounds 0).val []).2 = 0 := by
  rw [workingSetBound_eq_weighted_lruMisses]; simp

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.Tests
