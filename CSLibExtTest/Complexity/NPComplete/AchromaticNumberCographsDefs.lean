/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AchromaticNumberCographsDefs

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AchromaticNumberInstance) :
    achromaticNumberCographsDec (bitEncode i) = true ↔
      WellFormed i ∧ AchromaticNumberFeasible i := by
  simp [achromaticNumberCographsDec, bitDecode_bitEncode]

/-- A graph on two vertices contains no induced path on four vertices. -/
private theorem no_p4_of_two (E : List (ℕ × ℕ)) :
    ¬ (SimpleGraph.pathGraph 4).IsIndContained (Cslib.Complexity.Karp.edgeGraph 2 E) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The edge list `0 - 1 - 2 - 3` is the path on four vertices. -/
private theorem p4_graph :
    Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3)] = SimpleGraph.pathGraph 4 := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The decision problem accepts the single edge with the bound `2`. -/
example : achromaticNumberCographsDec
    (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, no_p4_of_two _, by decide⟩
  have hf : AchromaticNumberFeasible (2, [(0, 1)], 2) := ⟨2, le_rfl, [0, 1], by decide⟩
  simp [achromaticNumberCographsDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices form a well-formed cograph instance with achromatic number `1`: the
bound `2` is rejected. -/
example : achromaticNumberCographsDec
    (bitEncode ((2, [], 2) : AchromaticNumberInstance)) = false := by
  have hw : WellFormed ((2, [], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, no_p4_of_two _, by decide⟩
  have hf : ¬ AchromaticNumberFeasible (2, [], 2) := by
    rintro ⟨q, hq, c, -, -, -, -, hpair⟩
    dsimp only at hq
    obtain ⟨e, he, -⟩ := hpair 0 (by omega) 1 (by omega) (by decide)
    simp at he
  simp [achromaticNumberCographsDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2 - 3` is feasible for the bound `1` (colors alternate `0, 1`), but it is
an induced path on four vertices: the cograph clause rejects it. -/
example : AchromaticNumberFeasible (4, [(0, 1), (1, 2), (2, 3)], 1) ∧
    achromaticNumberCographsDec
      (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : AchromaticNumberInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3)], 1) : AchromaticNumberInstance) :=
    fun h => h.2.1 (by rw [p4_graph])
  exact ⟨⟨2, by decide, [0, 1, 0, 1], by decide⟩,
    by simp [achromaticNumberCographsDec, bitDecode_bitEncode, hw]⟩

/-- The bound `0` is feasible, but the instance must have `0 < K`. -/
example : AchromaticNumberFeasible (2, [(0, 1)], 0) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : AchromaticNumberInstance) :=
  ⟨⟨2, by decide, [0, 1], by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- A repeated edge is malformed for the underlying ACHROMATIC NUMBER instance. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : AchromaticNumberInstance) := fun h =>
  absurd h.1 (by unfold AchromaticNumber.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : achromaticNumberCographsDec [true] = false := by
  have h : bitDecode (α := AchromaticNumberInstance) [true] = none := rfl
  simp [achromaticNumberCographsDec, h]

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs
