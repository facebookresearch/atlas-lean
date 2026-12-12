/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.UnifiedBound
import Mathlib.Tactic.NormNum

/-! Tests of duplicate elimination and the two-step bound on an interleaved request list. -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.Tests

private abbrev exampleTrace : List (Fin 128) := [0, 64, 0, 65, 1]

-- The first occurrence of zero is stale; its later occurrence is the unique optimal
-- candidate for the final query. A last-request-only finger would be 64 ranks away.
example : latestPositions exampleTrace 4 = {1, 2, 3} ∧
    distinctKeysBetween exampleTrace 0 4 = 3 ∧ distinctKeysBetween exampleTrace 2 4 = 1 := by
  decide

example : unifiedAccessCharge exampleTrace 4 = 2 := by
  let cost (j : Fin exampleTrace.length) := ((latestPositions exampleTrace 4).filter (j < ·)).card +
    Nat.dist (exampleTrace.get j).val (exampleTrace.get 4).val + 2
  obtain ⟨k, hk, he, hm⟩ := unifiedAccessCharge_recency exampleTrace 4 (by decide)
  change unifiedAccessCharge exampleTrace 4 = Real.logb 2 (cost k) at he
  have hk2 : k = 2 := by
    have rule : ∀ i ∈ latestPositions exampleTrace 4, cost i ≤ cost 2 → i = 2 := by decide
    exact rule k hk (hm 2 (by decide))
  rw [he, hk2, show cost 2 = 4 by decide]
  change Real.logb 2 (4 : ℝ) = 2
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num

-- No fixed spatial separation between the two walks is needed.
example (m : ℕ) :
    let X : List (Fin (m + 5)) := [⟨0, by omega⟩, ⟨m + 4, by omega⟩, ⟨1, by omega⟩]
    unifiedAccessCharge X 2 ≤ 2 := by
  intro X
  apply unifiedAccessCharge_le_two X 0 2 rfl
  change Nat.dist 0 1 ≤ 1
  decide

-- Three consecutive positions in each of two separated runs. Only the first two
-- requests pay initialization or the initial jump; the other four cost at most eight.
example : (unifiedBound ([0, 64, 1, 65, 2, 66] : List (Fin 128))).val ≤
    Real.logb 2 130 + Real.logb 2 66 + 8 := by
  have h := unifiedBound_interleaved_le (0 : Fin 128) 64 [1, 65, 2, 66] (by decide)
  convert h using 1; norm_num [Nat.dist]

-- Empty trace, even over an empty universe, and singleton trace use the specified conventions.
example : (unifiedBound ([] : List (Fin 0))).val = 0 := by
  rw [(unifiedBound _).property]; exact Finset.sum_empty

example : (unifiedBound ([1] : List (Fin 2))).val = 2 := by
  rw [(unifiedBound _).property]
  change (∑ i : Fin 1, unifiedAccessCharge ([1] : List (Fin 2)) i) = 2
  rw [Fin.sum_univ_one]; simp only [unifiedAccessCharge, Fin.val_zero, dite_true]
  change Real.logb 2 (4 : ℝ) = 2
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.Tests
