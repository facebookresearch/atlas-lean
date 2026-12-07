/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    edgeColoringDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeColoringFeasible i := by
  simp [edgeColoringDec, bitDecode_bitEncode]

/-- The adjacency test accepts an edge in either orientation. -/
example : Adj [(0, 1)] 0 1 = true ∧ Adj [(0, 1)] 1 0 = true := by decide

/-- The adjacency test rejects a pair that is not listed. -/
example : Adj [(0, 1)] 0 2 = false := by decide

/-- The path `0 - 1 - 2` with two colors: its two edges meet at `1` and get `0` and `1`. -/
example :
    edgeColoringDec (bitEncode ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance) := by
    unfold WellFormed; decide
  have hf : EdgeColoringFeasible (3, [(0, 1), (1, 2)], 2) := ⟨[0, 1], rfl, by decide, by decide⟩
  simp [edgeColoringDec, bitDecode_bitEncode, hw, hf]

/-- The two edges of the path meet at `1`, so one color is not enough: the well-formed instance
is rejected. -/
example :
    edgeColoringDec (bitEncode ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) := by
    unfold WellFormed; decide
  have hf : ¬ EdgeColoringFeasible (3, [(0, 1), (1, 2)], 1) := by
    rintro ⟨c, hlen, hlt, hconf⟩
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
    have hx := hlt x (by simp)
    have hy := hlt y (by simp)
    dsimp only at hx hy
    exact hconf 0 (by decide) 1 (by decide) (by decide) (by decide) (by simp; omega)
  simp [edgeColoringDec, bitDecode_bitEncode, hw, hf]

/-- Disjoint edges may share a color. -/
example : EdgeColoringFeasible (4, [(0, 1), (2, 3)], 1) := ⟨[0, 0], rfl, by decide, by decide⟩

/-- Every color must be below `K`. -/
example : ¬ EdgeColoringFeasible (2, [(0, 1)], 0) := by
  rintro ⟨c, hlen, hlt, -⟩
  rcases c with _ | ⟨x, t⟩
  · simp at hlen
  · exact absurd (hlt x (by simp)) (by simp)

/-- A repeated edge is malformed, although its two copies take two colors feasibly. -/
example : EdgeColoringFeasible (2, [(0, 1), (0, 1)], 2) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : EdgeColoringInstance) :=
  ⟨⟨[0, 1], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- An edge listed in both directions is malformed, although it is feasible. -/
example : EdgeColoringFeasible (2, [(0, 1), (1, 0)], 2) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance) :=
  ⟨⟨[0, 1], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- An endpoint outside the vertex set is malformed, although one color covers the edge. -/
example : EdgeColoringFeasible (2, [(0, 2)], 1) ∧
    ¬ WellFormed ((2, [(0, 2)], 1) : EdgeColoringInstance) :=
  ⟨⟨[0], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A self-loop is malformed, although one color covers it. -/
example : EdgeColoringFeasible (1, [(0, 0)], 1) ∧
    ¬ WellFormed ((1, [(0, 0)], 1) : EdgeColoringInstance) :=
  ⟨⟨[0], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeColoringDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [edgeColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring
