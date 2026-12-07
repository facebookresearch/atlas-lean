/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    bipartiteLineGraphHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [bipartiteLineGraphHamiltonianPathDec, bitDecode_bitEncode]

/-- The single edge `{0, 1}`. -/
private abbrev oneEdge : SimpleGraph (Fin 2) := Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]

/-- The two disjoint edges `{0, 1}` and `{2, 3}`. -/
private abbrev twoEdges : SimpleGraph (Fin 4) := Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]

private theorem mem_oneEdge (e : Sym2 (Fin 2)) : e ∈ oneEdge.edgeSet ↔ e = s(0, 1) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide

private theorem mem_twoEdges (e : Sym2 (Fin 4)) :
    e ∈ twoEdges.edgeSet ↔ e = s(0, 1) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- Parity 2-colors any graph whose edges join an even and an odd vertex. -/
private theorem twoEdges_isBipartite : twoEdges.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h => by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all⟩

private theorem oneEdge_isBipartite : oneEdge.IsBipartite := by
  simpa using oneEdge.colorable_of_fintype

/-- The one-vertex graph is the line graph of a single edge, which is bipartite. -/
private theorem single_isBipartiteLineGraph :
    IsBipartiteLineGraph (Graph ((1, []) : HamiltonianPathUndirectedInstance)) := by
  refine ⟨2, oneEdge, oneEdge_isBipartite, ⟨?_⟩⟩
  exact
    { toFun := fun _ => ⟨s(0, 1), (mem_oneEdge _).2 rfl⟩
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ _
      right_inv := fun ⟨e, he⟩ => Subtype.ext ((mem_oneEdge e).1 he).symm
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.coe_fn_mk, SimpleGraph.lineGraph_adj_iff_exists, ne_eq,
          not_true_eq_false, false_and, false_iff]
        simp [Graph, Cslib.Complexity.Karp.edgeGraph, Subsingleton.elim a b] }

/-- Two isolated vertices form the line graph of two disjoint edges, which is bipartite. -/
private theorem pair_isBipartiteLineGraph :
    IsBipartiteLineGraph (Graph ((2, []) : HamiltonianPathUndirectedInstance)) := by
  refine ⟨4, twoEdges, twoEdges_isBipartite, ⟨?_⟩⟩
  exact
    { toFun := fun i => if i = 0 then ⟨s(0, 1), (mem_twoEdges _).2 (Or.inl rfl)⟩
        else ⟨s(2, 3), (mem_twoEdges _).2 (Or.inr rfl)⟩
      invFun := fun e => if e.1 = s(0, 1) then 0 else 1
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun ⟨e, he⟩ => by
        rcases (mem_twoEdges e).1 he with rfl | rfl <;> exact Subtype.ext (by simp)
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.coe_fn_mk]
        have hG : ¬ (Graph ((2, []) : HamiltonianPathUndirectedInstance)).Adj a b := by
          simp [Graph, Cslib.Complexity.Karp.edgeGraph]
        simp only [hG, iff_false, SimpleGraph.lineGraph_adj_iff_exists]
        fin_cases a <;> fin_cases b <;> simp [Sym2.mem_iff] }

/-- The one-vertex graph has the trivial Hamiltonian path and is accepted. -/
example : bipartiteLineGraphHamiltonianPathDec
    (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) = true := by
  have hw : WellFormed ((1, []) : HamiltonianPathUndirectedInstance) :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, single_isBipartiteLineGraph⟩
  have hf : HamiltonianPathUndirectedFeasible ((1, []) : HamiltonianPathUndirectedInstance) :=
    ⟨[0], by decide, rfl, fun v => by fin_cases v; simp, fun j h => by simp at h⟩
  simp [bipartiteLineGraphHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices are a well-formed bipartite line graph with no Hamiltonian path: the
decision problem rejects them. -/
example : bipartiteLineGraphHamiltonianPathDec
    (bitEncode ((2, []) : HamiltonianPathUndirectedInstance)) = false := by
  have hw : WellFormed ((2, []) : HamiltonianPathUndirectedInstance) :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, pair_isBipartiteLineGraph⟩
  have hf : ¬ HamiltonianPathUndirectedFeasible ((2, []) : HamiltonianPathUndirectedInstance) := by
    rintro ⟨p, -, hlen, -, hadj⟩
    have := hadj 0 (by simp at hlen ⊢; omega)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  simp [bipartiteLineGraphHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- The claw `K_{1,3}` is not a line graph: in `L(H)` its center would be an edge whose two
endpoints are shared by its three leaves, so two leaves would share an endpoint and be adjacent.
The bipartite-line-graph clause rejects it. -/
example : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)]) : HamiltonianPathUndirectedInstance) := by
  rintro ⟨-, k, H, -, ⟨e⟩⟩
  have hadj : ∀ u v : Fin 4,
      (Graph ((4, [(0, 1), (0, 2), (0, 3)]) : HamiltonianPathUndirectedInstance)).Adj u v ↔
        u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := fun i hi =>
    (SimpleGraph.lineGraph_adj_iff_exists.1
      (e.map_adj_iff.2 ((hadj 0 i).2 ⟨hi.symm, Or.inl rfl⟩))).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hi hj hij v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have h := e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩)
    exact ((hadj i j).1 h).2.elim hi hj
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

/-- The instance needs at least one vertex, as in HAMILTONIAN PATH. -/
example : ¬ WellFormed ((0, []) : HamiltonianPathUndirectedInstance) := fun h =>
  absurd h.1 (by unfold HamiltonianPathUndirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bipartiteLineGraphHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [bipartiteLineGraphHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
