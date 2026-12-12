/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FixedKColorabilityDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FixedKColorability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : GraphColoringInstance) :
    fixedKColorabilityDec k (bitEncode i) = true ↔ WellFormed k i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [fixedKColorabilityDec, bitDecode_bitEncode]

/-- Bitstrings that decode to no instance are rejected for every `k`. -/
private theorem rejects_undecodable (k : ℕ) (bits : List Bool)
    (h : bitDecode (α :=
        GraphColoringInstance) bits = none) : fixedKColorabilityDec k bits = false := by
  simp [fixedKColorabilityDec, h]

/-- A lone continuation bit is a truncated instance encoding, rejected for every `k`. -/
example (k : ℕ) : fixedKColorabilityDec k [true] = false := rejects_undecodable k [true] rfl

/-- Malformed instances are rejected for every `k`. -/
private theorem rejects_malformed (k : ℕ) (i : GraphColoringInstance) (h : ¬ WellFormed k i) :
    fixedKColorabilityDec k (bitEncode i) = false := by
  simp [fixedKColorabilityDec, bitDecode_bitEncode, h]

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

/-- The three-color problem accepts the triangle with three colors. -/
example : fixedKColorabilityDec 3 (bitEncode (triangle 3)) = true := by
  have hw : WellFormed 3 (triangle 3) := ⟨by unfold GraphColoring.WellFormed; decide, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
      (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [fixedKColorabilityDec, bitDecode_bitEncode, hw, hf]

/-- The three-color problem rejects `K_4`, which needs four colors. -/
example : WellFormed 3 (k4 3) ∧ fixedKColorabilityDec 3 (bitEncode (k4 3)) = false := by
  have hf : ¬ GraphColoring.GraphColoringFeasible (k4 3) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [k4_graph]
    exact top_not_colorable 3
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, rfl⟩,
    by simp [fixedKColorabilityDec, bitDecode_bitEncode, hf]⟩

/-- The three-color problem rejects an instance asking for two colors, though one edge is
2-colorable. -/
example : GraphColoring.GraphColoringFeasible ((2, [(0, 1)], 2) : GraphColoringInstance) ∧
    fixedKColorabilityDec 3 (bitEncode ((2, [(0, 1)], 2) : GraphColoringInstance)) = false := by
  refine ⟨SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk id fun h => h.ne), ?_⟩
  apply rejects_malformed 3 _
  intro h
  exact (by decide : (2 : ℕ) ≠ 3) h.2

/-- The four-color problem accepts `K_4` with four colors. -/
example : fixedKColorabilityDec 4 (bitEncode (k4 4)) = true := by
  have hw : WellFormed 4 (k4 4) := ⟨by unfold GraphColoring.WellFormed; decide, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible (k4 4) :=
    (Graph (k4 4)).colorable_of_fintype.mono (by simp)
  simp [fixedKColorabilityDec, bitDecode_bitEncode, hw, hf]

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
