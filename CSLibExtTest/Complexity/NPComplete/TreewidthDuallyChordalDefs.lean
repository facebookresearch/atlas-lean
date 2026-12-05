/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
  (DuallyChordal IsMaximumNeighbourhoodOrdering)

/-- A single edge `{0, 1}` with the bound `K`. -/
private abbrev edge (K : ℕ) : TreewidthInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with the bound `K`. -/
private abbrev triangle (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A complete graph on `n` vertices has treewidth at most `K` exactly when `n ≤ K + 1`. -/
private theorem top_feasible_iff {i : TreewidthInstance} (h : Graph i = ⊤) :
    TreewidthFeasible i ↔ i.1 ≤ i.2.2 + 1 := by
  rw [treewidthFeasible_iff, h, SimpleGraph.hasTreewidthAtMost_top_iff, Fintype.card_fin]

/-- The cycle `0 - 1 - 2 - 3 - 0` with the bound `K`. -/
private abbrev c4 (K : ℕ) : TreewidthInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], K)

/-- A complete graph is dually chordal: in any order each vertex is its own maximum neighbour. -/
private theorem top_duallyChordal (n : ℕ) : DuallyChordal (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨1, fun i => ⟨i, le_rfl, Or.inl rfl, fun k _ _ l _ _ => ?_⟩⟩
  by_cases h : l = i
  · exact Or.inl h
  · exact Or.inr (by simpa [eq_comm] using h)

set_option synthInstance.maxSize 512 in
/-- The 4-cycle is not dually chordal: the closed neighbourhoods of the neighbours of the first
vertex of any order cover all four vertices, and no closed neighbourhood does. -/
private theorem c4_not_duallyChordal : ¬ DuallyChordal (Graph (c4 0)) := by
  rintro ⟨σ, h⟩
  have hadj : ∀ u v : Fin 4, (Graph (c4 0)).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  obtain ⟨j, -, hj, hall⟩ := h 0
  have key : ∀ x, (x = σ 0 ∨ (Graph (c4 0)).Adj (σ 0) x) → ∀ y,
      (y = x ∨ (Graph (c4 0)).Adj x y) → (y = σ j ∨ (Graph (c4 0)).Adj (σ j) y) := by
    intro x hx y hy
    have := hall (σ.symm x) (Fin.zero_le _)
      (by rcases hx with rfl | hx <;> simp_all) (σ.symm y) (Fin.zero_le _)
      (by rcases hy with rfl | hy <;> simp_all)
    rcases this with h' | h'
    · exact Or.inl (by rw [← h']; simp)
    · exact Or.inr (by simpa using h')
  have hj' : σ j = σ 0 ∨ (Graph (c4 0)).Adj (σ 0) (σ j) := by
    rcases hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr hj
  simp only [hadj] at key hj'
  revert key hj'
  generalize σ 0 = u
  generalize σ j = w
  revert u w
  change ∀ u w : Fin 4, _
  decide

/-- The triangle is dually chordal and has treewidth `2`: accepted with the bound `2`. -/
example : treewidthDuallyChordalDec (bitEncode (triangle 2)) = true := by
  have hw : DuallyChordalWellFormed (triangle 2) := by
    refine ⟨by unfold WellFormed; decide, ?_⟩
    rw [triangle_graph]
    exact top_duallyChordal 3
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  simp [treewidthDuallyChordalDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `1` the triangle is a well-formed no-instance. -/
example : treewidthDuallyChordalDec (bitEncode (triangle 1)) = false := by
  have hf : ¬ TreewidthFeasible (triangle 1) := by rw [top_feasible_iff (triangle_graph 1)]; decide
  simp [treewidthDuallyChordalDec, bitDecode_bitEncode, hf]

/-- The 4-cycle is not dually chordal. -/
example : ¬ DuallyChordalWellFormed (c4 2) := fun h => c4_not_duallyChordal h.2

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthDuallyChordalDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
