/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxKCutDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MaxKCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxKCutInstance) :
    maxKCutDec (bitEncode i) = true ↔ WellFormed i ∧ MaxKCutFeasible i := by
  simp [maxKCutDec, bitDecode_bitEncode]

/-- Colors `0, 1` on the single edge cut it, so two colors give a cut of size `1`. -/
private theorem edge_feasible (k : ℕ) (hk : 2 ≤ k) :
    MaxKCutFeasible ((2, [(0, 1)], k, 1) : MaxKCutInstance) := by
  refine ⟨[0, 1], rfl, fun v hv => ?_, [(0, 1)], List.Sublist.refl _, le_rfl, by decide⟩
  change v < 2 at hv
  change [0, 1].getD v 0 < k
  interval_cases v <;> simp <;> omega

/-- The single edge with two parts and bound `1`: the decision problem accepts. -/
example : maxKCutDec (bitEncode ((2, [(0, 1)], 2, 1) : MaxKCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, 1) : MaxKCutInstance) := by unfold WellFormed; decide
  simp [maxKCutDec, bitDecode_bitEncode, hw, edge_feasible 2 le_rfl]

/-- With a single part both endpoints get color `0`, so no edge is cut: the well-formed bound
`1` is rejected. -/
example : WellFormed ((2, [(0, 1)], 1, 1) : MaxKCutInstance) ∧
    maxKCutDec (bitEncode ((2, [(0, 1)], 1, 1) : MaxKCutInstance)) = false := by
  have h : ¬ MaxKCutFeasible ((2, [(0, 1)], 1, 1) : MaxKCutInstance) := by
    rintro ⟨assign, -, hcol, cut, hsub, hlen, hcut⟩
    have h0 : assign.getD 0 0 = 0 := by have := hcol 0 (by decide); change _ < 1 at this; omega
    have h1 : assign.getD 1 0 = 0 := by have := hcol 1 (by decide); change _ < 1 at this; omega
    have hc : cut = [(0, 1)] := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
    subst hc
    exact hcut (0, 1) (by simp) (h0.trans h1.symm)
  exact ⟨by unfold WellFormed; decide, by simp [maxKCutDec, bitDecode_bitEncode, h]⟩

/-- Three parts cut all three edges of the triangle. -/
example : MaxKCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3, 3) : MaxKCutInstance) := by
  refine ⟨[0, 1, 2], rfl, fun v hv => ?_, [(0, 1), (1, 2), (0, 2)], List.Sublist.refl _, le_rfl,
    by decide⟩
  change v < 3 at hv
  interval_cases v <;> decide

/-- With no part at all no vertex can be colored, even with bound `0`. -/
example : ¬ MaxKCutFeasible ((1, [], 0, 0) : MaxKCutInstance) := fun ⟨_, _, hcol, _⟩ =>
  absurd (hcol 0 (by decide)) (Nat.not_lt_zero _)

/-- An edge listed in both directions is malformed, although two parts cut both entries. -/
example : MaxKCutFeasible ((2, [(0, 1), (1, 0)], 2, 2) : MaxKCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, 2) : MaxKCutInstance) := by
  refine ⟨⟨[0, 1], rfl, fun v hv => ?_, [(0, 1), (1, 0)], List.Sublist.refl _, le_rfl,
    by decide⟩, by unfold WellFormed; decide⟩
  change v < 2 at hv
  interval_cases v <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxKCutDec [true] = false := by
  have h : bitDecode (α := MaxKCutInstance) [true] = none := rfl
  simp [maxKCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxKCut
