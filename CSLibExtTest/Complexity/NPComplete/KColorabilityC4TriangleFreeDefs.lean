/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KColorabilityC4TriangleFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    kColorabilityC4TriangleFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  simp [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode]

/-- The edge on two vertices with `K` colours. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with `3` colours. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The square `0 - 1 - 2 - 3 - 0` with `2` colours. -/
private abbrev square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)

/-- The edge instance draws the complete graph on two vertices. -/
private theorem edge_graph : GraphColoring.Graph (edge 0) = ⊤ := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle instance draws the complete graph on three vertices. -/
private theorem triangle_graph : GraphColoring.Graph triangle = ⊤ := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The square instance draws Mathlib's cycle graph on four vertices. -/
private theorem square_graph : GraphColoring.Graph square = SimpleGraph.cycleGraph 4 := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `C₄` has four vertices, so it is not an induced subgraph of a graph on fewer. -/
private theorem c4_not_indContained {m : ℕ} (hm : m < 4) (G : SimpleGraph (Fin m)) :
    ¬ (SimpleGraph.cycleGraph 4).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The edge is well formed for any positive number of colours. -/
private theorem edge_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (edge K) :=
  ⟨⟨(by unfold GraphColoring.WellFormed; decide : GraphColoring.WellFormed (edge 0)), hK,
    c4_not_indContained (m := 2) (by decide) _⟩, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩

/-- The edge is `2`-colourable, and the decision problem accepts it. -/
example : kColorabilityC4TriangleFreeDec (bitEncode (edge 2)) = true := by
  have hf : GraphColoring.GraphColoringFeasible (edge 2) :=
    (GraphColoring.Graph (edge 2)).colorable_of_fintype.mono (by simp)
  simp [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, edge_wellFormed 2 (by decide), hf]

/-- One colour cannot colour an edge. -/
private theorem edge_not_one : ¬ GraphColoring.GraphColoringFeasible (edge 1) := by
  intro h
  have hcf := h.cliqueFree (by decide : 1 < 2)
  rw [show GraphColoring.Graph (edge 1) = ⊤ from edge_graph] at hcf
  exact hcf Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The decision problem rejects the well-formed edge with `1` colour. -/
example : WellFormed (edge 1) ∧ kColorabilityC4TriangleFreeDec (bitEncode (edge 1)) = false :=
  ⟨edge_wellFormed 1 (by decide),
    by simp [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, edge_not_one]⟩

/-- The triangle is `C₄`-free and `3`-colourable, so the parent problem accepts it, but the
triangle-free clause rejects it. -/
example : ChromaticNumberHFreeGraphs.WellFormed (SimpleGraph.cycleGraph 4) triangle ∧
    GraphColoring.GraphColoringFeasible triangle ∧ ¬ WellFormed triangle ∧
    kColorabilityC4TriangleFreeDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, h⟩
    rw [triangle_graph] at h
    exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
      c4_not_indContained (by decide) _⟩,
    (GraphColoring.Graph triangle).colorable_of_fintype.mono (by simp), hw,
    by simp [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- The square is triangle-free and `2`-colourable, but it is an induced `C₄`, so the decision
problem rejects it. -/
example : (GraphColoring.Graph square).CliqueFree 3 ∧
    GraphColoring.GraphColoringFeasible square ∧ ¬ WellFormed square ∧
    kColorabilityC4TriangleFreeDec (bitEncode square) = false := by
  have hc : GraphColoring.GraphColoringFeasible square := by
    rw [GraphColoring.GraphColoringFeasible, square_graph]
    exact SimpleGraph.Coloring.colorable
      (SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
        fun {u v} h => by fin_cases u <;> fin_cases v <;> revert h <;> decide)
  have hw : ¬ WellFormed square := fun h => h.1.2.2 (by rw [square_graph])
  exact ⟨hc.cliqueFree (by decide), hc, hw,
    by simp [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- The number of colours must be positive. -/
example : ¬ WellFormed (edge 0) := fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : kColorabilityC4TriangleFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [kColorabilityC4TriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree
