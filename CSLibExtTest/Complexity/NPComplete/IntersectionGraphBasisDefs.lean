/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntersectionGraphBasisDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphBasis

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The path `0 - 1 - 2` with basis bound `K`. -/
private abbrev path (K : ℕ) : IntersectionGraphBasisInstance := (3, [(0, 1), (1, 2)], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntersectionGraphBasisInstance) :
    intersectionGraphBasisDec (bitEncode i) = true ↔
      WellFormed i ∧ IntersectionGraphBasisFeasible i := by
  simp [intersectionGraphBasisDec, bitDecode_bitEncode]

/-- The path is the intersection graph of the sets `{0}`, `{0, 1}`, `{1}`. -/
private theorem path2_feasible : IntersectionGraphBasisFeasible (path 2) := by
  refine ⟨2, le_rfl, fun v => if v = 0 then {0} else if v = 1 then {0, 1} else {1}, ?_⟩
  simp only [Graph, adj_iff]
  decide

/-- The decision problem accepts the path with basis bound `2`. -/
example : intersectionGraphBasisDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [intersectionGraphBasisDec, bitDecode_bitEncode, hw, path2_feasible]

/-- One label cannot represent the path: it would make the two ends intersect. -/
private theorem path1_infeasible : ¬ IntersectionGraphBasisFeasible (path 1) := by
  rintro ⟨k, hk, S, h⟩
  have adj : ∀ u v : Fin 3, (u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 2) → (Graph (path 1)).Adj u v := by
    simp only [Graph, adj_iff]
    decide
  have h01 := (h 0 1 (by decide)).1 (adj 0 1 (by decide))
  have h12 := (h 1 2 (by decide)).1 (adj 1 2 (by decide))
  have n02 : ¬ (Graph (path 1)).Adj 0 2 := by
    simp only [Graph, adj_iff]
    decide
  change k ≤ 1 at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨x, -⟩ := h01
    exact x.elim0
  · obtain ⟨x, hx⟩ := h01
    obtain ⟨y, hy⟩ := h12
    rw [Finset.mem_inter] at hx hy
    obtain rfl : x = y := Subsingleton.elim x y
    exact n02 ((h 0 2 (by decide)).2 ⟨x, Finset.mem_inter.mpr ⟨hx.1, hy.2⟩⟩)

/-- The decision problem rejects the well-formed path with basis bound `1`. -/
example : WellFormed (path 1) ∧ intersectionGraphBasisDec (bitEncode (path 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [intersectionGraphBasisDec, bitDecode_bitEncode, path1_infeasible]

/-- An edge with basis bound `2`: one label suffices, so feasibility alone holds. -/
private theorem edge2_feasible :
    IntersectionGraphBasisFeasible ((2, [(0, 1)], 2) : IntersectionGraphBasisInstance) := by
  refine ⟨1, by decide, fun _ => {0}, ?_⟩
  simp only [Graph, adj_iff]
  decide

/-- Well-formedness caps the bound at the number of edges, so the decision problem rejects it. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : IntersectionGraphBasisInstance) ∧
    intersectionGraphBasisDec
      (bitEncode ((2, [(0, 1)], 2) : IntersectionGraphBasisInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : IntersectionGraphBasisInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [intersectionGraphBasisDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`, and an edge listed in both directions. -/
example : ¬ WellFormed (path 0) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : IntersectionGraphBasisInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : intersectionGraphBasisDec [true] = false := by
  have h : bitDecode (α := IntersectionGraphBasisInstance) [true] = none := rfl
  simp [intersectionGraphBasisDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphBasis
