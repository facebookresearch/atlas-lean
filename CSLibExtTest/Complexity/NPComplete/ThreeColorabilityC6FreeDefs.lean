/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    threeColorabilityC6FreeDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [threeColorabilityC6FreeDec, bitDecode_bitEncode]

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

/-- The triangle with three colors has too few vertices for an induced six-cycle: the decision
problem accepts it. -/
example : threeColorabilityC6FreeDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl, not_indContained_of_card (by decide) _ _⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
    (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityC6FreeDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` has no induced six-cycle but needs four colors: the decision problem rejects it. -/
example : WellFormed (k4 3) ∧ threeColorabilityC6FreeDec (bitEncode (k4 3)) = false := by
  have hf : ¬ GraphColoring.GraphColoringFeasible (k4 3) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [k4_graph]
    exact top_not_colorable 3
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, rfl,
      not_indContained_of_card (by decide) _ _⟩,
    by simp [threeColorabilityC6FreeDec, bitDecode_bitEncode, hf]⟩

/-- The six-cycle with three colors. -/
private abbrev hexagon : GraphColoringInstance := (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5,
    0)], 3)

/-- The graph of the six-cycle instance is the cycle graph. -/
private theorem hexagon_graph : Graph hexagon = SimpleGraph.cycleGraph 6 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Colors of the six-cycle by parity. -/
private def col6 : Fin 6 → Fin 3 := ![0, 1, 0, 1, 0, 1]

/-- The six-cycle is 3-colorable (even 2-colorable), but it is an induced six-cycle of itself: the
decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible hexagon ∧
    threeColorabilityC6FreeDec (bitEncode hexagon) = false := by
  have hw : ¬ WellFormed hexagon := fun h => h.2.2 (by rw [hexagon_graph])
  have key : ∀ u v : Fin 6, u - v = 1 ∨ v - u = 1 → col6 u ≠ col6 v := by decide
  refine ⟨⟨SimpleGraph.Coloring.mk col6 fun {u v} h => key u v ?_⟩,
    by simp [threeColorabilityC6FreeDec, bitDecode_bitEncode, hw]⟩
  rwa [hexagon_graph, SimpleGraph.cycleGraph_adj] at h

/-- The triangle with four colors is colorable, but the number of colors must be `3`. -/
example : GraphColoring.GraphColoringFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) :=
  ⟨(Graph (triangle 4)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityC6FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityC6FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
