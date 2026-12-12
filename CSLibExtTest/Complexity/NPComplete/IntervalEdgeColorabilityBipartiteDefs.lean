/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntervalEdgeColorabilityBipartiteInstance) :
    intervalEdgeColorabilityBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        IntervalEdgeColorabilityBipartiteFeasible i := by
  simp [intervalEdgeColorabilityBipartiteDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : IntervalEdgeColorabilityBipartiteInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Any edge coloring of a graph with one color class can be checked vertex by vertex: a subset of
`Fin 1` is order-connected. -/
private theorem ordConnected_fin_one (s : Set (Fin 1)) : s.OrdConnected :=
  ⟨fun x hx _ _ z _ => Subsingleton.elim x z ▸ hx⟩

/-- One edge on two vertices. -/
private abbrev edge : IntervalEdgeColorabilityBipartiteInstance := (2, [(0, 1)])

/-- The only edge of the single-edge graph is `0 1`. -/
private theorem edge_edgeSet (e : Sym2 (Fin 2)) (he : e ∈ (Graph edge).edgeSet) :
    e = s(0, 1) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, graph_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all

/-- The single edge with the one color `0`: the color is used and every vertex sees `{0}`, an
interval, so the decision problem accepts. -/
example : intervalEdgeColorabilityBipartiteDec (bitEncode edge) = true := by
  have hw : WellFormed edge :=
    ⟨by decide, ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩
  have hf : IntervalEdgeColorabilityBipartiteFeasible edge := by
    have he : s((0 : Fin 2), 1) ∈ (Graph edge).edgeSet := (graph_adj _ _ _).2 (by decide)
    refine ⟨1, one_pos, SimpleGraph.Coloring.mk (fun _ => 0) fun {e f} h => ?_,
      fun k => ⟨⟨_, he⟩, Subsingleton.elim _ _⟩, fun v => ordConnected_fin_one _⟩
    exact absurd (Subtype.ext ((edge_edgeSet _ e.2).trans (edge_edgeSet _ f.2).symm)) h.ne
  simp [intervalEdgeColorabilityBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- One vertex and no edges is a well-formed bipartite instance, but a palette of `t ≥ 1` colors
cannot all be used without edges: the decision problem rejects it. -/
example : WellFormed ((1, []) : IntervalEdgeColorabilityBipartiteInstance) ∧
    intervalEdgeColorabilityBipartiteDec (bitEncode ((1,
        []) : IntervalEdgeColorabilityBipartiteInstance)) = false := by
  have hf : ¬ IntervalEdgeColorabilityBipartiteFeasible ((1,
      []) : IntervalEdgeColorabilityBipartiteInstance) := by
    rintro ⟨t, ht, c, hsurj, -⟩
    obtain ⟨⟨e, he⟩, -⟩ := hsurj ⟨0, ht⟩
    induction e using Sym2.ind with
    | _ a b => simp at he
  exact ⟨⟨by decide, ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by
    simp [graph_adj] at h⟩⟩, by simp [intervalEdgeColorabilityBipartiteDec, bitDecode_bitEncode,
        hf]⟩

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : IntervalEdgeColorabilityBipartiteInstance) :=
    fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : intervalEdgeColorabilityBipartiteDec [true] = false := by
  have h : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) [true] = none := rfl
  simp [intervalEdgeColorabilityBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite
