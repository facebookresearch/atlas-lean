/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsDefs
import Mathlib.Combinatorics.SimpleGraph.Star

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    chromaticNumberLineGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ GraphColoringFeasible i := by
  simp [chromaticNumberLineGraphsDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`; bound `K`. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle is the complete graph on three vertices. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  revert u v
  decide

/-- The star with center `0` and leaves `1, 2, 3`. -/
private abbrev star : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

/-- Vertex `i` of the triangle is the star edge from the center to leaf `i + 1`. -/
private def starEdge (i : Fin 3) : star.edgeSet :=
  ⟨s(0, i.succ), (SimpleGraph.mem_edgeSet _).2
    (SimpleGraph.starGraph_adj.2 ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩)⟩

/-- Distinct triangle vertices give distinct star edges. -/
private theorem starEdge_injective : Function.Injective starEdge := fun _ _ h =>
  Fin.succ_injective _ (Sym2.congr_right.1 (congrArg Subtype.val h))

/-- Every star edge joins the center to some leaf `i + 1`. -/
private theorem starEdge_surjective : Function.Surjective starEdge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hab, h⟩ := SimpleGraph.starGraph_adj.1 ((SimpleGraph.mem_edgeSet _).1 he)
    rcases h with rfl | rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hab.symm
      exact ⟨j, rfl⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hab
      exact ⟨j, Subtype.ext Sym2.eq_swap⟩

/-- `starEdge` is a bijection onto the star's edges. -/
private theorem starEdge_bijective : Function.Bijective starEdge :=
  ⟨starEdge_injective, starEdge_surjective⟩

/-- The triangle is the line graph of the star `K₁,₃`: its three edges pairwise share the
center. -/
private theorem triangle_isLineGraph (K : ℕ) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (triangle K)) := by
  have tri_adj : ∀ a b : Fin 3, (Graph (triangle K)).Adj a b ↔ a ≠ b := fun a b => by
    rw [triangle_graph, SimpleGraph.top_adj]
  refine ⟨4, star, ⟨⟨Equiv.ofBijective starEdge starEdge_bijective, fun {a b} => ?_⟩⟩⟩
  rw [tri_adj, SimpleGraph.lineGraph_adj_iff_exists]
  simp only [Equiv.ofBijective_apply]
  constructor
  · exact fun h hab => h.1 (congrArg starEdge hab)
  · exact fun hab => ⟨fun h => hab (starEdge_injective h), 0, by simp [starEdge],
      by simp [starEdge]⟩

/-- The triangle is a well-formed line-graph instance for `0 < K ≤ 3`. -/
private theorem triangle_wellFormed (K : ℕ) (h0 : 0 < K) (h3 : K ≤ 3) :
    WellFormed (triangle K) :=
  ⟨⟨by dsimp only; decide, by dsimp only; decide⟩, triangle_isLineGraph K, h0, h3⟩

/-- The decision problem accepts the triangle with three colors. -/
example : chromaticNumberLineGraphsDec (bitEncode (triangle 3)) = true := by
  have hf : GraphColoringFeasible (triangle 3) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    exact (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype
  simp [chromaticNumberLineGraphsDec, bitDecode_bitEncode, triangle_wellFormed 3 (by decide)
    le_rfl, hf]

/-- It rejects the triangle with two colors: three pairwise adjacent vertices need three. -/
example : WellFormed (triangle 2) ∧
    chromaticNumberLineGraphsDec (bitEncode (triangle 2)) = false := by
  have hf : ¬ GraphColoringFeasible (triangle 2) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    intro h
    exact h.cliqueFree (show 2 < 3 by decide) Finset.univ ⟨by simp, by simp⟩
  exact ⟨triangle_wellFormed 2 (by decide) (by decide), by
    simp [chromaticNumberLineGraphsDec, bitDecode_bitEncode, hf]⟩

/-- The claw `K₁,₃` as an instance with two colors. -/
private abbrev claw : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], 2)

/-- Adjacency in the claw: distinct vertices, one of them the center `0`. -/
private theorem claw_adj (u v : Fin 4) : (Graph claw).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

/-- The claw is not a line graph: the center would be an edge `e` and each leaf an edge meeting
`e`; two leaves meet `e` at the same endpoint and so would be adjacent. -/
private theorem claw_not_isLineGraph : ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph claw) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := by
    intro i hi
    have h : (Graph claw).Adj 0 i := (claw_adj 0 i).2 ⟨hi.symm, Or.inl rfl⟩
    exact (SimpleGraph.lineGraph_adj_iff_exists.1 (e.map_adj_iff.2 h)).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hi hj hij v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hadj := e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩)
    exact ((claw_adj i j).1 hadj).2.elim hi hj
  obtain ⟨a, ha, ha1⟩ := meet 1 (by decide)
  obtain ⟨b, hb, hb2⟩ := meet 2 (by decide)
  obtain ⟨c, hc, hc3⟩ := meet 3 (by decide)
  by_cases hab : a = b
  · subst hab; exact apart 1 2 (by decide) (by decide) (by decide) a ha1 hb2
  have hz : (e 0 : Sym2 (Fin k)) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
  rw [hz, Sym2.mem_iff] at hc
  rcases hc with rfl | rfl
  · exact apart 1 3 (by decide) (by decide) (by decide) c ha1 hc3
  · exact apart 2 3 (by decide) (by decide) (by decide) c hb2 hc3

/-- Malformed: the claw. It is bipartite, so two colors suffice and the feasibility predicate
alone accepts it; it is not a line graph, so `WellFormed` rejects it. -/
example : GraphColoringFeasible claw ∧ chromaticNumberLineGraphsDec (bitEncode claw) = false := by
  have hw : ¬ WellFormed claw := fun h => claw_not_isLineGraph h.2.1
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => ?_⟩, by
    simp [chromaticNumberLineGraphsDec, bitDecode_bitEncode, hw]⟩
  rcases (claw_adj u v).1 h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]

/-- Malformed: four colors for three vertices, rejected by `K ≤ |V|`; and the bound `0`. -/
example : ¬ WellFormed (triangle 4) ∧ ¬ WellFormed (triangle 0) :=
  ⟨fun h => absurd h.2.2.2 (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticNumberLineGraphsDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs
