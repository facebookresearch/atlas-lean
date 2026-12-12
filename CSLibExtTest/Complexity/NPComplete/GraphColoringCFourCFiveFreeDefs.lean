/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    graphColoringCFourCFiveFreeDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [graphColoringCFourCFiveFreeDec, bitDecode_bitEncode]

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

/-- The cycle on 4 vertices with `K` colors. -/
private abbrev square (K : ℕ) : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], K)

/-- The graph of `square 0` is the cycle graph. -/
private theorem square_graph_zero : Graph (square 0) = SimpleGraph.cycleGraph 4 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `square K` does not depend on `K`. -/
private theorem square_graph (K : ℕ) : Graph (square K) = SimpleGraph.cycleGraph 4 :=
  square_graph_zero

/-- The cycle on 5 vertices with `K` colors. -/
private abbrev pentagon (K : ℕ) : GraphColoringInstance := (5, [(0, 1), (1, 2), (2, 3), (3, 4),
    (4, 0)], K)

/-- The graph of `pentagon 0` is the cycle graph. -/
private theorem pentagon_graph_zero : Graph (pentagon 0) = SimpleGraph.cycleGraph 5 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `pentagon K` does not depend on `K`. -/
private theorem pentagon_graph (K : ℕ) : Graph (pentagon K) = SimpleGraph.cycleGraph 5 :=
  pentagon_graph_zero

/-- Colors of the four-cycle by parity. -/
private def col4 : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Colors of the five-cycle: parity, with a third color on the last vertex. -/
private def col5 : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]

/-- The triangle with three colors has too few vertices for an induced four- or five-cycle: the
decision problem accepts it. -/
example : graphColoringCFourCFiveFreeDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide,
      not_indContained_of_card (by decide) _ _, not_indContained_of_card (by decide) _ _⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
      (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [graphColoringCFourCFiveFreeDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` has no induced cycle of length four or five but needs four colors: the decision problem
rejects three. -/
example : WellFormed (k4 3) ∧ graphColoringCFourCFiveFreeDec (bitEncode (k4 3)) = false := by
  have hw : WellFormed (k4 3) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_,
      not_indContained_of_card (by decide) _ _⟩
    rw [k4_graph]
    exact not_indContained_top _ (x := 0) (y := 2) (by decide)
      (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have hf : ¬ GraphColoring.GraphColoringFeasible (k4 3) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [k4_graph]
    exact top_not_colorable 3
  exact ⟨hw, by simp [graphColoringCFourCFiveFreeDec, bitDecode_bitEncode, hf]⟩

/-- The four-cycle is 2-colorable, but it is an induced four-cycle: the decision problem rejects
it. -/
example : GraphColoring.GraphColoringFeasible (square 2) ∧
    graphColoringCFourCFiveFreeDec (bitEncode (square 2)) = false := by
  have hw : ¬ WellFormed (square 2) := fun h => h.2.2.1 (by rw [square_graph])
  have key : ∀ u v : Fin 4, u - v = 1 ∨ v - u = 1 → col4 u ≠ col4 v := by decide
  refine ⟨⟨SimpleGraph.Coloring.mk col4 fun {u v} h => key u v ?_⟩,
    by simp [graphColoringCFourCFiveFreeDec, bitDecode_bitEncode, hw]⟩
  rwa [square_graph, SimpleGraph.cycleGraph_adj] at h

/-- The five-cycle is 3-colorable and has no induced four-cycle, but it is an induced five-cycle:
the decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible (pentagon 3) ∧
    graphColoringCFourCFiveFreeDec (bitEncode (pentagon 3)) = false := by
  have hw : ¬ WellFormed (pentagon 3) := fun h => h.2.2.2 (by rw [pentagon_graph])
  have key : ∀ u v : Fin 5, u - v = 1 ∨ v - u = 1 → col5 u ≠ col5 v := by decide
  refine ⟨⟨SimpleGraph.Coloring.mk col5 fun {u v} h => key u v ?_⟩,
    by simp [graphColoringCFourCFiveFreeDec, bitDecode_bitEncode, hw]⟩
  rwa [pentagon_graph, SimpleGraph.cycleGraph_adj] at h

/-- The triangle with four colors is colorable, but the number of colors may not exceed the
number of vertices. -/
example : GraphColoring.GraphColoringFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) :=
  ⟨(Graph (triangle 4)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1.2 (by decide)⟩

/-- No colors on no vertices is feasible, but the number of colors must be positive. -/
example : GraphColoring.GraphColoringFeasible ((0, [], 0) : GraphColoringInstance) ∧
    ¬ WellFormed ((0, [], 0) : GraphColoringInstance) :=
  ⟨⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0⟩,
    fun h => absurd h.2.1.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringCFourCFiveFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [graphColoringCFourCFiveFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
