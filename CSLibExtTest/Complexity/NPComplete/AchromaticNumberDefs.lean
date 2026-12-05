/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AchromaticNumberInstance) :
    achromaticNumberDec (bitEncode i) = true ↔ WellFormed i ∧ AchromaticNumberFeasible i := by
  simp [achromaticNumberDec, bitDecode_bitEncode]

/-- The single edge `{0, 1}` is complete: its two ends take the two colors of a complete
coloring. -/
private theorem edge_feasible : AchromaticNumberFeasible (2, [(0, 1)], 2) :=
  ⟨2, le_rfl, [0, 1], by decide⟩

/-- The decision problem accepts the single edge with the bound `2`. -/
example :
    achromaticNumberDec (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : AchromaticNumberInstance) := by
    unfold WellFormed; decide
  simp [achromaticNumberDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Two isolated vertices have achromatic number `1`: colors `0` and `1` would have to meet on
an edge, and there is none. -/
private theorem isolated_infeasible : ¬ AchromaticNumberFeasible (2, [], 2) := by
  rintro ⟨q, hq, c, -, -, -, -, hpair⟩
  dsimp only at hq
  obtain ⟨e, he, -⟩ := hpair 0 (by omega) 1 (by omega) (by decide)
  simp at he

/-- The decision problem rejects the well-formed edgeless instance with the bound `2`. -/
example :
    achromaticNumberDec (bitEncode ((2, [], 2) : AchromaticNumberInstance)) = false := by
  have hw : WellFormed ((2, [], 2) : AchromaticNumberInstance) := by unfold WellFormed; decide
  simp [achromaticNumberDec, bitDecode_bitEncode, hw, isolated_infeasible]

/-- Every used color needs a vertex: two vertices cannot use three colors, even on an edge. -/
example : ¬ AchromaticNumberFeasible (2, [(0, 1)], 3) := by
  rintro ⟨q, hq, c, -, -, hused, -⟩
  dsimp only at hq hused
  obtain ⟨v0, h0, e0⟩ := hused 0 (by omega)
  obtain ⟨v1, h1, e1⟩ := hused 1 (by omega)
  obtain ⟨v2, h2, e2⟩ := hused 2 (by omega)
  rcases (by omega : v0 = 0 ∨ v0 = 1) with rfl | rfl <;>
    rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl <;>
    rcases (by omega : v2 = 0 ∨ v2 = 1) with rfl | rfl <;> omega

/-- A repeated edge is malformed, although the coloring `[0, 1]` makes it feasible. -/
example : AchromaticNumberFeasible (2, [(0, 1), (0, 1)], 2) ∧
    achromaticNumberDec (bitEncode ((2, [(0, 1), (0, 1)], 2) : AchromaticNumberInstance)) =
      false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : AchromaticNumberInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨2, le_rfl, [0, 1], by decide⟩, by simp [achromaticNumberDec, bitDecode_bitEncode, hw]⟩

/-- An edge listed in both directions is malformed, although it is feasible. -/
example : AchromaticNumberFeasible (2, [(0, 1), (1, 0)], 2) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : AchromaticNumberInstance) :=
  ⟨⟨2, le_rfl, [0, 1], by decide⟩, by unfold WellFormed; decide⟩

/-- An endpoint outside `{0, …, n - 1}` is malformed, although reading its color as `0` makes
the instance feasible. -/
example : AchromaticNumberFeasible (2, [(0, 2)], 2) ∧
    ¬ WellFormed ((2, [(0, 2)], 2) : AchromaticNumberInstance) :=
  ⟨⟨2, le_rfl, [1, 0], by decide⟩, by unfold WellFormed; decide⟩

/-- A self-loop is malformed and is rejected. -/
example :
    achromaticNumberDec (bitEncode ((1, [(0, 0)], 1) : AchromaticNumberInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : AchromaticNumberInstance) := by
    unfold WellFormed; decide
  simp [achromaticNumberDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : achromaticNumberDec [true] = false := by
  have h : bitDecode (α := AchromaticNumberInstance) [true] = none := rfl
  simp [achromaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
