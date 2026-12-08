/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicChromaticIndexDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CubicChromaticIndexInstance) :
    cubicChromaticIndexDec (bitEncode i) = true ↔
      WellFormed i ∧ CubicChromaticIndexFeasible i := by
  simp [cubicChromaticIndexDec, bitDecode_bitEncode]

/-- The complete graph `K_4`, which is cubic. -/
private abbrev k4 : CubicChromaticIndexInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- The triangle, which is `2`-regular. -/
private abbrev triangle : CubicChromaticIndexInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- Colour the pair `{a, b}` by `(a xor b) - 1`: on `K_4` the three perfect matchings get
the colours `0, 1, 2`. -/
private def pairColor {n : ℕ} : Sym2 (Fin n) → Fin 3 :=
  Sym2.lift ⟨fun a b => ⟨(((a : ℕ) ^^^ (b : ℕ)) - 1) % 3, Nat.mod_lt _ (by decide)⟩,
    fun a b => Fin.ext (by dsimp only; rw [Nat.xor_comm])⟩

/-- On four vertices, distinct pairs that share a vertex get different colours. -/
private theorem pairColor_proper_four : ∀ x y : Sym2 (Fin 4), ¬ x.IsDiag → ¬ y.IsDiag →
    x ≠ y → (∃ v, v ∈ x ∧ v ∈ y) → pairColor x ≠ pairColor y := by
  decide

/-- On three vertices, distinct pairs that share a vertex get different colours. -/
private theorem pairColor_proper_three : ∀ x y : Sym2 (Fin 3), ¬ x.IsDiag → ¬ y.IsDiag →
    x ≠ y → (∃ v, v ∈ x ∧ v ∈ y) → pairColor x ≠ pairColor y := by
  decide

/-- The edges of `K_4` are three-colourable: colour each edge by its perfect matching. -/
private theorem k4_feasible : CubicChromaticIndexFeasible k4 :=
  ⟨SimpleGraph.Coloring.mk (fun e => pairColor e.1) fun {e₁ e₂} h => by
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, hv⟩ := h
    exact pairColor_proper_four _ _ (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₁.2)
      (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₂.2) (fun h => hne (Subtype.ext h)) hv⟩

/-- `K_4` is drawn as the complete graph on four vertices. -/
private theorem k4_graph : Graph k4 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K_4` is a well-formed cubic graph. -/
private theorem k4_wellFormed : WellFormed k4 := by
  refine ⟨by decide, ?_⟩
  rw [k4_graph]
  convert SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
  simp

/-- The decision problem accepts `K_4`, whose chromatic index is `3`. -/
example : cubicChromaticIndexDec (bitEncode k4) = true := by
  simp [cubicChromaticIndexDec, bitDecode_bitEncode, k4_wellFormed, k4_feasible]

/-- The triangle's edges are three-colourable, but it is `2`-regular, so it is malformed and
rejected. -/
example : CubicChromaticIndexFeasible triangle ∧ ¬ WellFormed triangle ∧
    cubicChromaticIndexDec (bitEncode triangle) = false := by
  have hf : CubicChromaticIndexFeasible triangle :=
    ⟨SimpleGraph.Coloring.mk (fun e => pairColor e.1) fun {e₁ e₂} h => by
      rw [SimpleGraph.lineGraph_adj_iff_exists] at h
      obtain ⟨hne, hv⟩ := h
      exact pairColor_proper_three _ _ (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₁.2)
        (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₂.2) (fun h => hne (Subtype.ext h)) hv⟩
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, hreg⟩
    classical
    have h3 := hreg (0 : Fin 3)
    have hlt := (Graph triangle).degree_lt_card_verts (0 : Fin 3)
    simp only [Fintype.card_fin] at hlt
    omega
  exact ⟨hf, hw, by simp [cubicChromaticIndexDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((4, [(0, 1), (1, 0)]) : CubicChromaticIndexInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cubicChromaticIndexDec [true] = false := by
  have h : bitDecode (α := CubicChromaticIndexInstance) [true] = none := rfl
  simp [cubicChromaticIndexDec, h]

end MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex
