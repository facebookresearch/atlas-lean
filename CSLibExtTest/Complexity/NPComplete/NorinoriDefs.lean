/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NorinoriDefs

namespace MetaMathlibExt.Complexity.NPComplete.Norinori

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NorinoriInstance) :
    norinoriDec (bitEncode i) = true ↔ WellFormed i ∧ NorinoriFeasible i := by
  simp [norinoriDec, bitDecode_bitEncode]

/-- A `1 × 2` grid forming one region. -/
private abbrev pair : NorinoriInstance := [[0, 0]]

/-- A `1 × 1` grid forming one region. -/
private abbrev single : NorinoriInstance := [[0]]

/-- An induced subgraph is preconnected when any two distinct vertices of the graph are
adjacent. -/
private theorem preconnected_of_complete {V : Type*} {G : SimpleGraph V} (s : Set V)
    (h : ∀ a b, a ≠ b → G.Adj a b) : (G.induce s).Preconnected := by
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (G := G.induce s) (h a.1 b.1 fun h' => hab (Subtype.ext h'))

/-- The two squares of `pair` are adjacent. -/
private theorem pair_complete (a b : Fin (rows pair) × Fin (cols pair)) (hab : a ≠ b) :
    (Grid pair).Adj a b := by
  revert a b
  decide

/-- Painting both squares of `pair` black solves it. -/
private theorem pair_feasible : NorinoriFeasible pair :=
  ⟨fun _ _ => true, by decide, by decide⟩

/-- A one-square region cannot hold two black squares. -/
private theorem single_not_feasible : ¬ NorinoriFeasible single := by
  rintro ⟨b, -, h⟩
  have := h (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hle := Finset.card_le_univ (Finset.univ.filter
    fun y : Fin (rows single) × Fin (cols single) =>
      region single y = region single (⟨0, by decide⟩, ⟨0, by decide⟩) ∧ b y.1 y.2 = true)
  rw [this] at hle
  exact absurd hle (by decide)

/-- The decision problem accepts the `1 × 2` grid forming one region. -/
example : norinoriDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, fun k =>
    preconnected_of_complete _ pair_complete⟩, pair_feasible⟩

/-- It rejects the `1 × 1` grid, a well-formed instance whose one region has one square. -/
example : WellFormed single ∧ norinoriDec (bitEncode single) = false := by
  refine ⟨⟨by decide, by decide, by decide, fun k =>
    preconnected_of_complete _ fun a b hab => absurd ?_ hab⟩, by
    simp [norinoriDec, bitDecode_bitEncode, single_not_feasible]⟩
  revert a b
  decide

/-- It rejects a ragged grid: the missing square reads as region `0`, the top row of black
squares still solves it, and only the equal-length check rejects it. -/
example : NorinoriFeasible ([[0, 0], [0]] : NorinoriInstance) ∧
    norinoriDec (bitEncode ([[0, 0], [0]] : NorinoriInstance)) = false := by
  have hw : ¬ WellFormed ([[0, 0], [0]] : NorinoriInstance) := fun h =>
    absurd (h.2.2.1 [0] (by simp)) (by decide)
  exact ⟨⟨fun r _ => decide (r = 0), by decide, by decide⟩, by
    simp [norinoriDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : norinoriDec [true] = false := by
  have h : bitDecode (α := NorinoriInstance) [true] = none := rfl
  simp [norinoriDec, h]

end MetaMathlibExt.Complexity.NPComplete.Norinori
