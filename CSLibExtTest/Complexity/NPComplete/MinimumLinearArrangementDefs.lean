/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumLinearArrangementInstance) :
    minimumLinearArrangementDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumLinearArrangementFeasible i := by
  simp [minimumLinearArrangementDec, bitDecode_bitEncode]

/-- A numbering of three vertices is one of the six orders. -/
private theorem perm3 (perm : List ℕ) (hp : perm.Perm (List.range 3)) :
    perm ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by
  have hl := hp.length_eq
  have hn := hp.nodup_iff.mpr List.nodup_range
  have hm : ∀ x ∈ perm, x < 3 := fun x hx => List.mem_range.mp (hp.subset hx)
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hl
  have ha := hm a (by simp)
  have hb := hm b (by simp)
  have hc := hm c (by simp)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

/-- Whatever the numbering, the two edges of the path `0 - 1 - 2` have total length at least
`2`. -/
private theorem p3_not_feasible :
    ¬ MinimumLinearArrangementFeasible ((3, [(0, 1), (1, 2)],
        1) : MinimumLinearArrangementInstance) := by
  rintro ⟨perm, hp, hsum⟩
  have key : ∀ p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
      1 < ([(0, 1), (1, 2)].map fun e : ℕ × ℕ => Nat.dist (p.idxOf e.1) (p.idxOf e.2)).sum := by
    decide
  exact absurd hsum (not_le.mpr (key perm (perm3 perm hp)))

/-- The numbering `0, 1, 2` gives the path total length `2`. -/
private theorem p3_feasible :
    MinimumLinearArrangementFeasible ((3, [(0, 1), (1, 2)],
        2) : MinimumLinearArrangementInstance) :=
  ⟨[0, 1, 2], (show [0, 1, 2].Perm (List.range 3) by decide), by decide⟩

/-- The path `0 - 1 - 2` with bound `2`: the decision problem accepts. -/
example : minimumLinearArrangementDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : MinimumLinearArrangementInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : MinimumLinearArrangementInstance) := by
    unfold WellFormed; decide
  simp [minimumLinearArrangementDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The path with bound `1` is well formed but rejected. -/
example : WellFormed ((3, [(0, 1), (1, 2)], 1) : MinimumLinearArrangementInstance) ∧
    minimumLinearArrangementDec
      (bitEncode ((3, [(0, 1), (1, 2)], 1) : MinimumLinearArrangementInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [minimumLinearArrangementDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- In every order of the triangle, one edge joins the two ends: total length `4`, so the bound
`3` is infeasible. -/
example : ¬ MinimumLinearArrangementFeasible
    ((3, [(0, 1), (1, 2), (0, 2)], 3) : MinimumLinearArrangementInstance) := by
  rintro ⟨perm, hp, hsum⟩
  have key : ∀ p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
      3 < ([(0, 1), (1, 2), (0, 2)].map fun e : ℕ × ℕ =>
        Nat.dist (p.idxOf e.1) (p.idxOf e.2)).sum := by
    decide
  exact absurd hsum (not_le.mpr (key perm (perm3 perm hp)))

/-- The bound `0` is allowed: with no edges it is met. -/
example : minimumLinearArrangementDec
    (bitEncode ((2, [], 0) : MinimumLinearArrangementInstance)) = true := by
  have hw : WellFormed ((2, [], 0) : MinimumLinearArrangementInstance) := by
    unfold WellFormed; decide
  have hf : MinimumLinearArrangementFeasible ((2, [], 0) : MinimumLinearArrangementInstance) :=
    ⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), by decide⟩
  simp [minimumLinearArrangementDec, bitDecode_bitEncode, hw, hf]

/-- An edge listed in both directions is malformed, although its two entries have total
length `2`. -/
example : MinimumLinearArrangementFeasible
      ((2, [(0, 1), (1, 0)], 2) : MinimumLinearArrangementInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : MinimumLinearArrangementInstance) :=
  ⟨⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), by decide⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumLinearArrangementDec [true] = false := by
  have h : bitDecode (α := MinimumLinearArrangementInstance) [true] = none := rfl
  simp [minimumLinearArrangementDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement
