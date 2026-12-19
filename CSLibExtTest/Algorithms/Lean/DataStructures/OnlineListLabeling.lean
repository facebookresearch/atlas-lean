/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.OnlineListLabeling

/-! Tests for the left-packed policy, its admissibility and its update costs. -/

namespace OnlineListLabeling.Tests

private abbrev fit : 4 ≤ 8 := by decide

-- With four spare slots, inserting 3 into 1, 4, 7 moves 4 and 7 as well as the new key.
-- Removing 3 in the reverse update also costs three. This is not a universal lower bound.
example :
    let before := packed fit ({1, 4, 7} : Finset ℕ) (by decide)
    let after := packed fit (insert 3 ({1, 4, 7} : Finset ℕ)) (by decide)
    relabelingCost (some before) after = 3 ∧ relabelingCost (some after) before = 3 := by
  have costs := packed_insert_delete_cost fit ({1, 4, 7} : Finset ℕ) (x := 3) (by decide) (by decide)
  exact costs

-- At the right-hand end only the inserted key is charged. At the left-hand end *all* keys
-- change position. The corresponding deletions have exactly the same costs.
example (k : ℕ) :
    let s := Finset.Icc 1 k
    let n := k + 1
    let before := packed (n := n) (m := n) le_rfl s (by simp [s, n, Nat.card_Icc])
    let after := packed (n := n) (m := n) le_rfl (insert 0 s) (by simp [s, n, Nat.card_Icc])
    relabelingCost (some before) after = k + 1 ∧ relabelingCost (some after) before = k + 1 := by
  dsimp only
  have fresh : 0 ∉ Finset.Icc 1 k := by simp
  have h := packed_insert_delete_cost (n := k + 1) (m := k + 1) le_rfl (Finset.Icc 1 k) fresh
    (by simp [fresh, Nat.card_Icc])
  have allPos : (Finset.Icc 1 k).filter (0 < ·) = Finset.Icc 1 k := by
    apply Finset.filter_true_of_mem; intro j hj; exact (Finset.mem_Icc.mp hj).1
  simpa only [allPos, Nat.card_Icc, Nat.add_sub_cancel] using h

example : relabelingCost (some (packed fit ({1, 4, 7} : Finset ℕ) (by decide)))
    (packed fit (insert 10 ({1, 4, 7} : Finset ℕ)) (by decide)) = 1 :=
  (packed_insert_delete_cost fit ({1, 4, 7} : Finset ℕ) (x := 10) (by decide) (by decide)).1

-- On exactly the same ordered keys, gaps can avoid the two shifts: the identity
-- embedding of the keys into eight slots leaves slot 3 free between slots 1 and 4.
private def sparse (s : Finset (Fin 8)) (hc : s.card ≤ 4) : Layout (Fin 8) 4 8 :=
  ⟨s, hc, OrderEmbedding.subtype (· ∈ s)⟩

example : relabelingCost (some (sparse {1, 4, 7} (by decide)))
    (sparse {1, 3, 4, 7} (by decide)) = 1 := by decide +kernel

-- The joint law records the intermediate layout as well as the final one.
example : executionLaw (packedPolicy (α := ℕ) fit) [.insert 5, .insert 1] =
    PMF.pure [packed fit {5} (by decide), packed fit {1, 5} (by decide)] := by
  simp [executionLaw, executionFrom, packedPolicy, contents, update]

-- Key values can be far apart; the rank-and-operation histories still agree. Repeatedly
-- trying to delete the same key is not a legal history.
example :
    rankHistory [.insert (1 : ℕ), .insert 7, .insert 3, .delete 7] =
      rankHistory [.insert (10 : ℕ), .insert 99, .insert 11, .delete 99] := by rfl

example : ¬ Legal 4 [.insert (2 : ℕ), .delete 2, .delete 2] := by
  intro h
  have := (h ⟨2, by decide⟩).1
  exact (by decide : 2 ∉ contents [.insert (2 : ℕ), .delete 2]) this

-- With zero capacity and zero slots, the packed policy is still admissible (no legal update).
example : Admissible (packedPolicy (α := ℕ) (n := 0) (m := 0) le_rfl) :=
  packedPolicy_admissible le_rfl

end OnlineListLabeling.Tests
