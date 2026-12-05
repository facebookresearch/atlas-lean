/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BBalancedCutDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BBalancedCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BBalancedCutInstance) :
    bBalancedCutDec (bitEncode i) = true ↔ WellFormed i ∧ BBalancedCutFeasible i := by
  simp [bBalancedCutDec, bitDecode_bitEncode]

/-- Two vertices of weight `1` joined by an edge of cost `c`, balance `1/2`, bound `K`. -/
private abbrev pair (c K : ℕ) : BBalancedCutInstance := (2, [1, 1], [(0, 1, c)], (1, 2), K)

/-- The cut `{0}` is balanced (each side weighs `1`, half of `2`) and cuts the edge of cost `1`. -/
private theorem pair_feasible : BBalancedCutFeasible (pair 1 1) :=
  ⟨{0}, by decide, by decide, by decide⟩

set_option synthInstance.maxSize 1024 in
/-- A balanced cut of `pair 2 1` separates the two vertices, so it cuts the edge of cost
`2 > 1`. -/
private theorem pair_infeasible : ¬ BBalancedCutFeasible (pair 2 1) := by
  rintro ⟨C, hC, hbal, hcut⟩
  have hsub : C ∈ ({0, 1} : Finset ℕ).powerset := Finset.mem_powerset.2 fun v hv => by
    have : v < 2 := hC v hv
    interval_cases v <;> simp
  have key : ∀ C ∈ ({0, 1} : Finset ℕ).powerset,
      ¬ (1 * weight (pair 2 1) (Finset.range 2) ≤
        2 * min (weight (pair 2 1) C) (weight (pair 2 1) (Finset.range 2 \ C)) ∧
        cutCost (pair 2 1) C ≤ 1) := by
    decide
  exact key C hsub ⟨hbal, hcut⟩

/-- The decision problem accepts the encoding of `pair 1 1`. -/
example : bBalancedCutDec (bitEncode (pair 1 1)) = true := by
  have hw : WellFormed (pair 1 1) := by unfold WellFormed; decide
  simp [bBalancedCutDec, bitDecode_bitEncode, hw, pair_feasible]

/-- It rejects the encoding of the well-formed instance `pair 2 1`. -/
example : WellFormed (pair 2 1) ∧ bBalancedCutDec (bitEncode (pair 2 1)) = false :=
  ⟨by unfold WellFormed; decide, by simp [bBalancedCutDec, bitDecode_bitEncode, pair_infeasible]⟩

/-- The empty cut is not balanced for `b = 1/2`: one side weighs `0`. -/
example : ¬ (1 * weight (pair 2 1) (Finset.range 2) ≤
    2 * min (weight (pair 2 1) ∅) (weight (pair 2 1) (Finset.range 2 \ ∅))) := by
  decide

/-- The cut cost counts the edges with exactly one end in the cut: the cut `{0, 1}` cuts
nothing. -/
example : cutCost (pair 2 1) {0, 1} = 0 ∧ cutCost (pair 2 1) {1} = 2 := by decide

/-- Malformed: balance `b = 0`. The empty cut then qualifies, so the feasibility predicate alone
accepts the instance; `WellFormed` rejects it. -/
example : BBalancedCutFeasible ((2, [1, 1], [(0, 1, 2)], (0, 2), 1) : BBalancedCutInstance) ∧
    bBalancedCutDec
      (bitEncode ((2, [1, 1], [(0, 1, 2)], (0, 2), 1) : BBalancedCutInstance)) = false := by
  have hw : ¬ WellFormed ((2, [1, 1], [(0, 1, 2)], (0, 2), 1) : BBalancedCutInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨∅, by simp, by decide, by decide⟩, by simp [bBalancedCutDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: balance `2/3 > 1/2`, the edge listed in both orientations, and `K = 0`. -/
example : ¬ WellFormed ((2, [1, 1], [(0, 1, 1)], (2, 3), 1) : BBalancedCutInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], (1, 2), 1) : BBalancedCutInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 1)], (1, 2), 0) : BBalancedCutInstance) :=
  ⟨fun h => absurd h.2.2.2.2.2.1 (by decide), fun h => absurd h.2.2.2.1 (by decide),
    fun h => absurd h.2.2.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bBalancedCutDec [true] = false := by
  have h : bitDecode (α := BBalancedCutInstance) [true] = none := rfl
  simp [bBalancedCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.BBalancedCut
