/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ColoringK15TriangleFreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    coloringK15TriangleFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoringFeasible i := by
  simp [coloringK15TriangleFreeDec, bitDecode_bitEncode]

/-- The edge on two vertices with `K` colours. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The star `K_{1,5}` with centre `0` and `2` colours. -/
private abbrev star : GraphColoringInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], 2)

/-- The triangle on `0, 1, 2` with `3` colours. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The edge instance draws the complete graph on two vertices. -/
private theorem edge_graph : Graph (edge 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The star instance draws Mathlib's star with centre `0`. -/
private theorem star_graph : Graph star = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle instance draws the complete graph on three vertices. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K_{1,5}` embeds into the star with centre `0` as an induced subgraph. -/
private def k15Emb :
    completeBipartiteGraph (Fin 1) (Fin 5) ↪g SimpleGraph.starGraph (0 : Fin 6) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd h.symm (Fin.succ_ne_zero b)
    · exact absurd h (Fin.succ_ne_zero a)
    · exact congrArg Sum.inr (Fin.succ_injective _ h)
  map_rel_iff' := by
    intro a b
    show (SimpleGraph.starGraph (0 : Fin 6)).Adj (Sum.elim (fun _ => 0) Fin.succ a)
      (Sum.elim (fun _ => 0) Fin.succ b) ↔ _
    rcases a with a | a <;> rcases b with b | b <;>
      simp [SimpleGraph.starGraph_adj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- `K_{1,5}` has six vertices, so it does not embed into a graph on two vertices. -/
private theorem k15_not_indContained_two (G : SimpleGraph (Fin 2)) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 5)).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The edge is well formed for any positive number of colours. -/
private theorem edge_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (edge K) :=
  ⟨(by unfold GraphColoring.WellFormed; decide : GraphColoring.WellFormed (edge 0)), hK,
    SimpleGraph.cliqueFree_of_card_lt (by simp), k15_not_indContained_two _⟩

/-- The edge is `2`-colourable, and the decision problem accepts it. -/
example : coloringK15TriangleFreeDec (bitEncode (edge 2)) = true := by
  have hf : GraphColoringFeasible (edge 2) := (Graph (edge 2)).colorable_of_fintype.mono (by simp)
  simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, edge_wellFormed 2 (by decide), hf]

/-- One colour cannot colour an edge. -/
private theorem edge_not_one : ¬ GraphColoringFeasible (edge 1) := by
  intro h
  have hcf := h.cliqueFree (by decide : 1 < 2)
  rw [show Graph (edge 1) = ⊤ from edge_graph] at hcf
  exact hcf Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The decision problem rejects the well-formed edge with `1` colour. -/
example : WellFormed (edge 1) ∧ coloringK15TriangleFreeDec (bitEncode (edge 1)) = false :=
  ⟨edge_wellFormed 1 (by decide),
    by simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, edge_not_one]⟩

/-- The star `K_{1,5}` is triangle-free and `2`-colourable, but it is an induced `K_{1,5}`, so
the decision problem rejects it. -/
example : (Graph star).CliqueFree 3 ∧ GraphColoringFeasible star ∧ ¬ WellFormed star ∧
    coloringK15TriangleFreeDec (bitEncode star) = false := by
  have hc : GraphColoringFeasible star :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
      rw [star_graph, SimpleGraph.starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩
  have hw : ¬ WellFormed star := fun h => h.2.2.2 (by rw [star_graph]; exact ⟨k15Emb⟩)
  exact ⟨hc.cliqueFree (by decide), hc, hw,
    by simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- The triangle is `3`-colourable, but the triangle-free clause rejects it. -/
example : GraphColoringFeasible triangle ∧ ¬ WellFormed triangle ∧
    coloringK15TriangleFreeDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, -, h, -⟩
    rw [triangle_graph] at h
    exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  exact ⟨(Graph triangle).colorable_of_fintype.mono (by simp), hw,
    by simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, hw]⟩

/-- The number of colours must be positive. -/
example : ¬ WellFormed (edge 0) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : coloringK15TriangleFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [coloringK15TriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree
