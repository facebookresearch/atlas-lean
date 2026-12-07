/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AchromaticNumberInstance) :
    achromaticNumberCoBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ AchromaticNumberFeasible i := by
  simp [achromaticNumberCoBipartiteDec, bitDecode_bitEncode]

/-- Every graph on two vertices has a bipartite complement. -/
private theorem compl_isBipartite_two (E : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph 2 E)ᶜ.IsBipartite := by
  simpa using (Cslib.Complexity.Karp.edgeGraph 2 E)ᶜ.colorable_of_fintype

/-- The edgeless graph on three vertices: its complement is the triangle. -/
private theorem empty_three : Cslib.Complexity.Karp.edgeGraph 3 [] = ⊥ := by
  ext u v
  simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The complement of the edgeless graph on three vertices is a triangle, not bipartite. -/
private theorem empty_three_compl_not_isBipartite :
    ¬ (Cslib.Complexity.Karp.edgeGraph 3 [])ᶜ.IsBipartite := by
  intro h
  rw [empty_three, compl_bot] at h
  exact SimpleGraph.Colorable.cliqueFree h (by decide : 2 < 3) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The single edge `{0, 1}` with bound `2` is well-formed: its complement is edgeless. -/
private theorem edge_wellFormed : WellFormed (2, [(0, 1)], 2) :=
  ⟨by unfold AchromaticNumber.WellFormed; decide, compl_isBipartite_two _, by decide, le_rfl⟩

/-- The decision problem accepts the single edge with the bound `2`. -/
example : achromaticNumberCoBipartiteDec
    (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance)) = true := by
  have hf : AchromaticNumberFeasible (2, [(0, 1)], 2) := ⟨2, le_rfl, [0, 1], by decide⟩
  simp [achromaticNumberCoBipartiteDec, bitDecode_bitEncode, edge_wellFormed, hf]

/-- Two isolated vertices form the complement of an edge, a well-formed instance with
achromatic number `1`: the bound `2` is rejected. -/
example : achromaticNumberCoBipartiteDec
    (bitEncode ((2, [], 2) : AchromaticNumberInstance)) = false := by
  have hw : WellFormed ((2, [], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, compl_isBipartite_two _, by decide, le_rfl⟩
  have hf : ¬ AchromaticNumberFeasible (2, [], 2) := by
    rintro ⟨q, hq, c, -, -, -, -, hpair⟩
    dsimp only at hq
    obtain ⟨e, he, -⟩ := hpair 0 (by omega) 1 (by omega) (by decide)
    simp at he
  simp [achromaticNumberCoBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- Three isolated vertices are feasible for the bound `1` (one color, no pair to meet), but
their complement is a triangle: the co-bipartite clause rejects them. -/
example : AchromaticNumberFeasible (3, [], 1) ∧
    achromaticNumberCoBipartiteDec (bitEncode ((3, [], 1) : AchromaticNumberInstance)) =
      false := by
  have hw : ¬ WellFormed ((3, [], 1) : AchromaticNumberInstance) := fun h =>
    empty_three_compl_not_isBipartite h.2.1
  exact ⟨⟨1, le_rfl, [0, 0, 0], by decide⟩,
    by simp [achromaticNumberCoBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- The bound `0` is feasible, but the instance must have `0 < K`. -/
example : AchromaticNumberFeasible (2, [(0, 1)], 0) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : AchromaticNumberInstance) :=
  ⟨⟨2, by decide, [0, 1], by decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- A bound above the number of vertices is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : AchromaticNumberInstance) := fun h =>
  absurd h.2.2.2 (by decide)

/-- A self-loop is malformed for the underlying ACHROMATIC NUMBER instance. -/
example : ¬ WellFormed ((2, [(0, 0)], 1) : AchromaticNumberInstance) := fun h =>
  absurd h.1 (by unfold AchromaticNumber.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : achromaticNumberCoBipartiteDec [true] = false := by
  have h : bitDecode (α := AchromaticNumberInstance) [true] = none := rfl
  simp [achromaticNumberCoBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
