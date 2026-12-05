/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OneSidedCrossingMinimizationDefs

namespace MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OneSidedCrossingMinimizationInstance) :
    oneSidedCrossingMinimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ OneSidedCrossingMinimizationFeasible i := by
  simp [oneSidedCrossingMinimizationDec, bitDecode_bitEncode]

/-- Layers `U = [0, 1]` and `W = [2, 3]` with the edges `0 - 3` and `1 - 2`, and bound `K`. -/
private abbrev twist (K : ℕ) : OneSidedCrossingMinimizationInstance :=
  ([0, 1], [2, 3], [(0, 3), (1, 2)], K)

/-- Layers `U = [0, 1]` and `W = [2, 3]` with all four edges (`K_{2,2}`), and bound `K`. -/
private abbrev k22 (K : ℕ) : OneSidedCrossingMinimizationInstance :=
  ([0, 1], [2, 3], [(0, 2), (0, 3), (1, 2), (1, 3)], K)

/-- In the order `W = [2, 3]` the two edges of `twist` cross once; reversed, not at all. -/
example : crossings [0, 1] [2, 3] [(0, 3), (1, 2)] = 1 ∧
    crossings [0, 1] [3, 2] [(0, 3), (1, 2)] = 0 := by decide

/-- Each crossing of `K_{2,2}` is counted once, in either order of `W`. -/
example : crossings [0, 1] [2, 3] [(0, 2), (0, 3), (1, 2), (1, 3)] = 1 ∧
    crossings [0, 1] [3, 2] [(0, 2), (0, 3), (1, 2), (1, 3)] = 1 := by decide

/-- Reversing `W` removes the crossing of `twist`; the decision problem accepts it with
`K = 0`. -/
example : oneSidedCrossingMinimizationDec (bitEncode (twist 0)) = true := by
  have hw : WellFormed (twist 0) := by unfold WellFormed; decide
  have hf : OneSidedCrossingMinimizationFeasible (twist 0) := ⟨[3, 2], by decide, by decide⟩
  simp [oneSidedCrossingMinimizationDec, bitDecode_bitEncode, hw, hf]

/-- Every order of `W` draws `K_{2,2}` with a crossing. -/
private theorem k22_infeasible : ¬ OneSidedCrossingMinimizationFeasible (k22 0) := by
  rintro ⟨order, hp, hc⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hp.length_eq
  have hn : [a, b].Nodup := hp.nodup_iff.2 (by decide)
  have ha : a ∈ [2, 3] := hp.subset (by simp)
  have hb : b ∈ [2, 3] := hp.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> revert hc hn <;> decide

/-- The decision problem rejects the well-formed `K_{2,2}` with `K = 0`, and accepts it with
`K = 1`. -/
example : WellFormed (k22 0) ∧ oneSidedCrossingMinimizationDec (bitEncode (k22 0)) = false ∧
    oneSidedCrossingMinimizationDec (bitEncode (k22 1)) = true := by
  have hw : ∀ K, WellFormed (k22 K) := fun _ => (by unfold WellFormed; decide : WellFormed (k22 0))
  have hf : OneSidedCrossingMinimizationFeasible (k22 1) := ⟨[2, 3], by decide, by decide⟩
  exact ⟨hw 0, by simp [oneSidedCrossingMinimizationDec, bitDecode_bitEncode, k22_infeasible],
    by simp [oneSidedCrossingMinimizationDec, bitDecode_bitEncode, hw, hf]⟩

/-- Malformed: an edge listed twice. Its copies share an endpoint in `U` and do not cross, so
the feasibility predicate accepts the instance with `K = 0`; `WellFormed` rejects it. -/
example : OneSidedCrossingMinimizationFeasible
      (([0, 1], [2], [(0, 2), (0, 2)], 0) : OneSidedCrossingMinimizationInstance) ∧
    ¬ WellFormed (([0, 1], [2], [(0, 2), (0, 2)], 0) : OneSidedCrossingMinimizationInstance) :=
  ⟨⟨[2], by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: an edge whose first end is not in `U`, and one listed from `W` to `U`. -/
example : ¬ WellFormed (([0, 1], [2], [(5, 2)], 0) : OneSidedCrossingMinimizationInstance) ∧
    ¬ WellFormed (([0, 1], [2], [(2, 0)], 0) : OneSidedCrossingMinimizationInstance) := by
  unfold WellFormed; decide

/-- Malformed: a repeated vertex in either layer. -/
example : ¬ WellFormed (([0, 0], [2], [], 0) : OneSidedCrossingMinimizationInstance) ∧
    ¬ WellFormed (([0], [2, 2], [], 0) : OneSidedCrossingMinimizationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : oneSidedCrossingMinimizationDec [true] = false := by
  have h : bitDecode (α := OneSidedCrossingMinimizationInstance) [true] = none := rfl
  simp [oneSidedCrossingMinimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization
