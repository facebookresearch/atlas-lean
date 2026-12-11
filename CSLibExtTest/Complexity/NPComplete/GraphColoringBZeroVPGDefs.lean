/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    graphColoringBZeroVPGDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [graphColoringBZeroVPGDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : GraphColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {a b : ℕ} (hab : b < a) (H : SimpleGraph (Fin a))
    (G : SimpleGraph (Fin b)) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- A pattern with two distinct non-adjacent vertices is not an induced subgraph of a complete
graph. -/
private theorem not_indContained_top {W : Type*} {n : ℕ} (H : SimpleGraph W) {x y : W}
    (hxy : x ≠ y) (hn : ¬ H.Adj x y) : ¬ H.IsIndContained (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  exact hn (f.map_rel_iff.mp ((SimpleGraph.top_adj _ _).2 (f.injective.ne hxy)))

/-- A complete graph on `k + 1` vertices has no proper coloring with `k` colors. -/
private theorem top_not_colorable (k : ℕ) : ¬ (⊤ : SimpleGraph (Fin (k + 1))).Colorable k := by
  rintro ⟨c⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  exact c.valid ((SimpleGraph.top_adj a b).2 hab) he

/-- The complete graph on 3 vertices with `K` colors. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], K)

/-- The graph of `triangle 0` is complete. -/
private theorem triangle_graph_zero : Graph (triangle 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `triangle K` does not depend on `K`. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := triangle_graph_zero

/-- The complete graph on 4 vertices with `K` colors. -/
private abbrev k4 (K : ℕ) : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
    (2, 3)], K)

/-- The graph of `k4 0` is complete. -/
private theorem k4_graph_zero : Graph (k4 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `k4 K` does not depend on `K`. -/
private theorem k4_graph (K : ℕ) : Graph (k4 K) = ⊤ := k4_graph_zero

/-- Segments meet exactly when the larger lower corner lies below the smaller upper corner. -/
private theorem icc_inter_nonempty (a b c d : ℕ × ℕ) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ⊔ c ≤ b ⊓ d := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- A complete graph is a `B₀`-VPG graph: every vertex gets the single grid point `(0, 0)`. -/
private theorem top_isBZeroVPG (n : ℕ) : IsBZeroVPG (⊤ : SimpleGraph (Fin n)) :=
  ⟨fun _ => (0, 0), fun _ => (0, 0), fun _ => ⟨le_rfl, Or.inl rfl⟩, fun u v huv => by
    simp [huv]⟩

/-- The horizontal segments `[0, 1]`, `[1, 2]`, `[2, 3]` at height `0` meet only consecutively, so
the path `0 - 1 - 2` is a `B₀`-VPG graph. -/
private theorem path_isBZeroVPG :
    IsBZeroVPG (Graph ((3, [(0, 1), (1, 2)], 2) : GraphColoringInstance)) := by
  refine ⟨![(0, 0), (1, 0), (2, 0)], ![(1, 0), (2, 0), (3, 0)], by decide, fun u v huv => ?_⟩
  rw [icc_inter_nonempty, graph_adj]
  revert huv
  revert u v
  decide

/-- The triangle with three colors: all three vertices sit on one grid point, and three colors
suffice, so the decision problem accepts. -/
example : graphColoringBZeroVPGDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide, triangle_graph 3 ▸ top_isBZeroVPG 3⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
      (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [graphColoringBZeroVPGDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` is a `B₀`-VPG graph (four segments on one point) but needs four colors: the decision
problem rejects three. -/
example : WellFormed (k4 3) ∧ graphColoringBZeroVPGDec (bitEncode (k4 3)) = false := by
  have hw : WellFormed (k4 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide, k4_graph 3 ▸ top_isBZeroVPG 4⟩
  have hf : ¬ GraphColoring.GraphColoringFeasible (k4 3) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [k4_graph]
    exact top_not_colorable 3
  exact ⟨hw, by simp [graphColoringBZeroVPGDec, bitDecode_bitEncode, hf]⟩

/-- Segments that only share an endpoint still meet: `[0, 1]` and `[1, 2]` share `(1, 0)`. -/
example : (Set.Icc ((0 : ℕ), (0 : ℕ)) (1, 0) ∩ Set.Icc (1, 0) (2, 0)).Nonempty :=
  (icc_inter_nonempty _ _ _ _).2 (by decide)

/-- Disjoint segments do not meet: `[0, 1]` and `[2, 3]` at height `0`. -/
example : ¬ (Set.Icc ((0 : ℕ), (0 : ℕ)) (1, 0) ∩ Set.Icc (2, 0) (3, 0)).Nonempty := by
  rw [icc_inter_nonempty]
  decide

/-- The path `0 - 1 - 2` is a `B₀`-VPG graph and 2-colorable, but the number of colors must be at
least `3`: the decision problem rejects it. -/
example : IsBZeroVPG (Graph ((3, [(0, 1), (1, 2)], 2) : GraphColoringInstance)) ∧
    GraphColoring.GraphColoringFeasible ((3, [(0, 1), (1, 2)], 2) : GraphColoringInstance) ∧
    graphColoringBZeroVPGDec (bitEncode ((3, [(0, 1), (1, 2)],
        2) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2)], 2) : GraphColoringInstance) := fun h =>
    absurd h.2.1.1 (by decide)
  have key : ∀ u v : Fin 3, u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨
      ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) → u.val % 2 ≠ v.val % 2 := by decide
  exact ⟨path_isBZeroVPG, ⟨SimpleGraph.Coloring.mk
    (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
    fun {u v} h e => key u v ((graph_adj _ _ _).1 h) (congrArg Fin.val e)⟩,
    by simp [graphColoringBZeroVPGDec, bitDecode_bitEncode, hw]⟩

/-- The triangle with four colors is a colorable `B₀`-VPG graph, but the number of colors may not
exceed the number of vertices. -/
example : GraphColoring.GraphColoringFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) :=
  ⟨(Graph (triangle 4)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1.2 (by decide)⟩

/-- A repeated edge is malformed for the underlying GRAPH K-COLORABILITY instance. -/
example : ¬ WellFormed ((3, [(0, 1), (0, 1)], 3) : GraphColoringInstance) := fun h =>
  absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringBZeroVPGDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [graphColoringBZeroVPGDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG
