/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphsDefs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DominatingSetInstance) :
    dominatingSetUndirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode]

/-- A one-vertex path, viewed as a path in a tree. -/
private theorem point_path {m : ℕ} (T : SimpleGraph (Fin m)) (a : Fin m) :
    ∃ (x y : Fin m) (p : T.Walk x y), p.IsPath ∧ p.support.toFinset = {a} :=
  ⟨a, a, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- The single edge `{0, 1}` is an undirected path graph: both vertices get the one-vertex path
of the one-vertex tree, and those paths meet. -/
private theorem edge_isUndirectedPathGraph :
    IsUndirectedPathGraph (Graph ((2, [(0, 1)], 1) : DominatingSetInstance)) := by
  refine ⟨1, SimpleGraph.pathGraph 1, SimpleGraph.isTree_pathGraph.2 (by decide),
    fun _ => {0}, fun _ => point_path _ 0, fun u v huv => ?_⟩
  simp only [Finset.inter_self, Finset.singleton_nonempty, iff_true, Graph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Two isolated vertices form an undirected path graph: in the tree with one edge `{0, 1}`,
vertex `v` gets the one-vertex path at `v`, and the two paths are disjoint. -/
private theorem pair_isUndirectedPathGraph :
    IsUndirectedPathGraph (Graph ((2, [], 1) : DominatingSetInstance)) := by
  refine ⟨2, SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph.2 (by decide),
    fun v => {v}, fun v => point_path _ v, fun u v huv => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.not_mem_nil,
    or_self, and_false, false_iff, Finset.not_nonempty_iff_eq_empty]
  exact Finset.disjoint_singleton.2 huv |>.eq_bot

/-- One endpoint dominates the single edge, an undirected path graph: accepted with `K = 1`. -/
example : dominatingSetUndirectedPathGraphsDec
    (bitEncode ((2, [(0, 1)], 1) : DominatingSetInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : DominatingSetInstance) :=
    ⟨by unfold DominatingSet.WellFormed; decide, edge_isUndirectedPathGraph, by decide, by decide⟩
  have hf : DominatingSetFeasible ((2, [(0, 1)], 1) : DominatingSetInstance) :=
    ⟨{0}, by decide, fun v => by
      fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩
  simp [dominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices form an undirected path graph that one vertex cannot dominate: the
well-formed instance is rejected with `K = 1`. -/
example : dominatingSetUndirectedPathGraphsDec
    (bitEncode ((2, [], 1) : DominatingSetInstance)) = false := by
  have hw : WellFormed ((2, [], 1) : DominatingSetInstance) :=
    ⟨by unfold DominatingSet.WellFormed; decide, pair_isUndirectedPathGraph, by decide, by decide⟩
  have hf : ¬ DominatingSetFeasible ((2, [], 1) : DominatingSetInstance) := by
    rintro ⟨S, hS, hdom⟩
    have mem : ∀ v : Fin 2, v ∈ S := fun v => by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
    have := Finset.card_le_card (fun v _ => mem v : (Finset.univ : Finset (Fin 2)) ⊆ S)
    simp at this hS
    omega
  simp [dominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : DominatingSetInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 3) : DominatingSetInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- An edge listed in both directions is malformed for the underlying DOMINATING SET instance. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : DominatingSetInstance) := fun h =>
  absurd h.1 (by unfold DominatingSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
