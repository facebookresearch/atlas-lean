/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RatioCutDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.RatioCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RatioCutInstance) :
    ratioCutDec (bitEncode i) = true ↔ WellFormed i ∧ RatioCutFeasible i := by
  simp [ratioCutDec, bitDecode_bitEncode]

/-- One edge `0 1` of capacity `c`, one commodity `0 → 1` of demand `1`, and bound `K`. -/
private abbrev pair (c K : ℕ) : RatioCutInstance := (2, [(0, 1, c)], [(0, 1, 1)], K)

/-- Cutting `{0}` from `{1}` cuts capacity `1` and demand `1`. -/
example : capacity (pair 1 1) {0} = 1 ∧ demand (pair 1 1) {0} = 1 := by decide

/-- A cut with both endpoints on one side cuts no demand. -/
example : demand (pair 1 1) {0, 1} = 0 := by decide

/-- The cut `{0}` has ratio `1 / 1 ≤ 1`: the decision problem accepts. -/
example : ratioCutDec (bitEncode (pair 1 1)) = true := by
  have hw : WellFormed (pair 1 1) := by unfold WellFormed; decide
  have hf : RatioCutFeasible (pair 1 1) := ⟨{0}, by decide, by decide, by decide⟩
  simp [ratioCutDec, bitDecode_bitEncode, hw, hf]

/-- With capacity `2`, the only cuts with demand (`{0}` and `{1}`) have ratio `2 > 1`: the decision
problem rejects. -/
example : WellFormed (pair 2 1) ∧ ratioCutDec (bitEncode (pair 2 1)) = false := by
  have hf : ¬ RatioCutFeasible (pair 2 1) := by
    rintro ⟨V, hV, hd, hc⟩
    have hsub : V ∈ (Finset.range 2).powerset :=
      Finset.mem_powerset.mpr fun v hv => Finset.mem_range.mpr (hV v hv)
    have key : ∀ V ∈ (Finset.range 2).powerset,
        ¬ (0 < demand (pair 2 1) V ∧ capacity (pair 2 1) V ≤ 1 * demand (pair 2 1) V) := by
      decide
    exact key V hsub ⟨hd, hc⟩
  exact ⟨by unfold WellFormed; decide, by simp [ratioCutDec, bitDecode_bitEncode, hf]⟩

/-- With no edges every cut has capacity `0`, so `K = 0` is met, but `K` must be positive. -/
example : RatioCutFeasible ((2, [], [(0, 1, 1)], 0) : RatioCutInstance) ∧
    ¬ WellFormed ((2, [], [(0, 1, 1)], 0) : RatioCutInstance) :=
  ⟨⟨{0}, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- One unordered pair listed in both orientations is malformed, though the cut `{0}` has ratio
`2 / 1 ≤ 2`. -/
example : RatioCutFeasible ((2, [(0, 1, 1), (1, 0, 1)], [(0, 1, 1)], 2) : RatioCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 1)], [(0, 1, 1)], 2) : RatioCutInstance) :=
  ⟨⟨{0}, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A commodity joining a vertex to itself is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 1)], [(0, 0, 1)], 1) : RatioCutInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : ratioCutDec [true] = false := by
  have h : bitDecode (α := RatioCutInstance) [true] = none := rfl
  simp [ratioCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.RatioCut
