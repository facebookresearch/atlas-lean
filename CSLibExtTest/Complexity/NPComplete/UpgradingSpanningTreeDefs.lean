/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UpgradingSpanningTreeInstance) :
    upgradingSpanningTreeDec (bitEncode i) = true ↔ WellFormed i ∧ UpgradingSpanningTreeFeasible i := by
  simp [upgradingSpanningTreeDec, bitDecode_bitEncode]

/-- `upgradedWeight` takes `d₀` with no endpoint upgraded, `d₁` with one, and `d₂` with both. -/
example : upgradedWeight ∅ (0, 1, 5, 3, 1) = 5 ∧ upgradedWeight {1} (0, 1, 5, 3, 1) = 3 ∧
    upgradedWeight {0, 1} (0, 1, 5, 3, 1) = 1 := by decide

/-- A single vertex needs no upgrade and no edge. -/
example :
    upgradingSpanningTreeDec (bitEncode ((1, [], [0], 0, 1) : UpgradingSpanningTreeInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨⟨by decide, ⟨fun u v => by rw [Subsingleton.elim u v]⟩, by simp, rfl,
    by decide⟩, ∅, by simp, by simp, [], List.nil_sublist _, .of_subsingleton, by simp⟩

/-- Both vertex upgrades cost `2`, above the budget `1`, and without one the only spanning
tree, the edge `0 - 1`, weighs `5 > 4`. -/
example :
    upgradingSpanningTreeDec
        (bitEncode ((2, [(0, 1, 5, 3, 1)], [2, 2], 4, 1) : UpgradingSpanningTreeInstance)) =
          false := by
  have hf : ¬ UpgradingSpanningTreeFeasible
      ((2, [(0, 1, 5, 3, 1)], [2, 2], 4, 1) : UpgradingSpanningTreeInstance) := by
    rintro ⟨W, hW, hK, T, hT, htree, hD⟩
    have hK' : ∑ v ∈ W, ([2, 2] : List ℕ).getD v 0 ≤ 1 := hK
    obtain rfl : W = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have hv2 := Finset.mem_range.1 (hW hv)
      have := Finset.single_le_sum (f := fun v => ([2, 2] : List ℕ).getD v 0)
        (fun _ _ => Nat.zero_le _) hv
      interval_cases v <;> exact absurd (this.trans hK') (by decide)
    rcases List.sublist_singleton.1 hT with rfl | rfl
    · have := htree.connected.preconnected 0 1
      have hbot : edgesGraph 2 [] = ⊥ := by
        ext u v
        simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph]
      rw [hbot, SimpleGraph.reachable_bot] at this
      exact absurd this (by decide)
    · exact absurd hD (by decide)
  simp [upgradingSpanningTreeDec, bitDecode_bitEncode, hf]

/-- Weights that increase with upgrading are malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1, 1, 3, 5)], [2, 2], 4, 1) : UpgradingSpanningTreeInstance) :=
  fun h => absurd (h.2.2.1 _ (List.mem_singleton_self _)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : upgradingSpanningTreeDec [true] = false := by
  have h : bitDecode (α := UpgradingSpanningTreeInstance) [true] = none := rfl
  simp [upgradingSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree
