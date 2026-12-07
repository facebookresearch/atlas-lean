/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.Arborescence
import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ArborescenceTests

open Arborescence DirectedAdjacency Function TopologicalSort
open scoped BigOperators

-- Use the public edge-list adapter to build concrete graphs without reducing `Edge`.
private def graph {n : Nat} (arcs : List (Fin n × Fin n)) : DirectedAdjacency (Fin n) :=
  BellmanFord.toDirectedAdjacency (arcs.map fun e => ⟨e.1, e.2, 0⟩)

private theorem edge_graph {n : Nat} {arcs : List (Fin n × Fin n)} {u v : Fin n} :
    (graph arcs).Edge u v ↔ (u, v) ∈ arcs := by
  rw [graph, BellmanFord.edge_toDirectedAdjacency_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl, rfl⟩
    exact hab
  · intro h
    exact ⟨_, ⟨(u, v), h, rfl⟩, rfl, rfl⟩

private def inArcs : List (Fin 3 × Fin 3) := [(2, 1), (1, 0), (2, 1)]
private def outArcs : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

private theorem in_edge {u v : Fin 3} :
    (graph inArcs).Edge u v ↔ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [edge_graph]
  simp only [inArcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  tauto

private theorem out_edge {u v : Fin 3} :
    (graph outArcs).Edge u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  simp only [edge_graph, outArcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

private theorem in_reaches_root (v : Fin 3) : (graph inArcs).Reachable v 0 := by
  rw [reachable_iff_reflTransGen]
  fin_cases v
  · exact .refl
  · exact .single (in_edge.mpr (Or.inr ⟨rfl, rfl⟩))
  · exact .head (in_edge.mpr (Or.inl ⟨rfl, rfl⟩)) (.single (in_edge.mpr (Or.inr ⟨rfl, rfl⟩)))

private theorem root_reaches_out (v : Fin 3) : (graph outArcs).Reachable 0 v := by
  rw [reachable_iff_reflTransGen]
  fin_cases v
  · exact .refl
  · exact .single (out_edge.mpr (Or.inl ⟨rfl, rfl⟩))
  · exact .head (out_edge.mpr (Or.inl ⟨rfl, rfl⟩)) (.single (out_edge.mpr (Or.inr ⟨rfl, rfl⟩)))

example : IsBranching (graph inArcs).transpose (graph inArcs).transpose (some 0) := by
  apply isBranching_transpose_some_iff.mpr
  refine ⟨fun _ _ h => h, ?_, ?_, in_reaches_root⟩
  · intro v
    simp [in_edge]
  · intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · refine ⟨0, in_edge.mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      intro u hu
      simpa [in_edge] using hu
    · refine ⟨1, in_edge.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro u hu
      simpa [in_edge] using hu

private theorem out_is_arborescence : IsBranching (graph outArcs) (graph outArcs) (some 0) := by
  apply isBranching_some_iff.mpr
  refine ⟨fun _ _ h => h, ?_, ?_, root_reaches_out⟩
  · intro v
    simp [out_edge]
  · intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · refine ⟨0, out_edge.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro u hu
      simpa [out_edge] using hu
    · refine ⟨1, out_edge.mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      intro u hu
      simpa [out_edge] using hu

-- Clients can use the same instance as a rooted digraph or forget the specified root.
example : (graph outArcs).toDigraph.IsRootedTree 0 :=
  (isBranching_some_iff_isRootedTree.mp out_is_arborescence).2

example : IsBranching (graph outArcs) (graph outArcs) none :=
  out_is_arborescence.of_some

-- The candidate is not a subgraph of the graph without arcs.
example : ¬ IsBranching (graph []) (graph outArcs) (some 0) := by
  intro h
  have hedge := (isBranching_some_iff.mp h).1 0 1 (out_edge.mpr (Or.inl ⟨rfl, rfl⟩))
  simp only [edge_graph, List.not_mem_nil] at hedge

-- A singleton with no arcs reaches its root by the empty walk.
example : IsBranching (graph ([] : List (Fin 1 × Fin 1))) (graph []) (some 0) := by
  apply isBranching_some_iff.mpr
  refine ⟨fun _ _ h => h, ?_, ?_, ?_⟩
  · simp only [edge_graph, List.not_mem_nil, not_false_eq_true, implies_true]
  · intro v hv
    exact (hv (Subsingleton.elim _ _)).elim
  · intro v
    exact reachable_iff_reflTransGen.mpr (by rw [Subsingleton.elim v 0])

-- A singleton loop violates the rooted no-incoming-arc condition.
example : ¬ IsBranching (graph ([(0, 0)] : List (Fin 1 × Fin 1))) (graph [(0, 0)]) (some 0) := by
  intro h
  exact (isBranching_some_iff.mp h).2.1 0 (edge_graph.mpr (by decide))

-- It also prevents an unrooted branching: the list `[0]` is a directed cycle.
example : ¬ IsBranching (graph ([(0, 0)] : List (Fin 1 × Fin 1))) (graph [(0, 0)]) none := by
  intro h
  apply (isAcyclic_iff_no_directedCycle _).mp (isBranching_none_iff.mp h).2.2
  refine ⟨[0], (directedCycleIn_iff _ _ _).mpr ⟨by simp, by decide, by simp, ?_, ?_⟩⟩
  · exact edge_graph.mpr (by decide)
  · exact fun v _ => (graph ([(0, 0)] : List (Fin 1 × Fin 1))).vertices_complete v

example : IsBranching (graph ([] : List (Fin 0 × Fin 0))) (graph []) none := by
  apply isBranching_none_iff.mpr
  refine ⟨fun _ _ h => h, fun u => Fin.elim0 u, (isAcyclic_iff_no_directedCycle _).mpr ?_⟩
  rintro ⟨cycle, hcycle⟩
  obtain ⟨hne, _, _, _, _⟩ := (directedCycleIn_iff _ _ _).mp hcycle
  exact Fin.elim0 (cycle.head hne)

private def parent (v : Fin 3) : Fin 3 := if v = 2 then 1 else 0
private def cost (u v : Fin 3) : Nat := if u = 0 then 100 else if v = 0 then 2 else 3

private theorem in_edge_iff_parent (u v : Fin 3) :
    (graph inArcs).Edge u v ↔ u ≠ 0 ∧ parent u = v := by
  rw [in_edge]
  fin_cases u <;> fin_cases v <;> decide

-- The explicit iteration lengths are 0, 1, and 2; the fixed point is not an arc.
example : IsBranching (graph inArcs).transpose (graph inArcs).transpose (some 0) := by
  apply isBranching_transpose_some_iff_exists_parent.mpr
  refine ⟨parent, by decide, ?_, ?_, in_edge_iff_parent⟩
  · intro v hv
    exact (in_edge_iff_parent v (parent v)).mpr ⟨hv, rfl⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

-- Hand sum: 1 → 0 costs 2, 2 → 1 costs 3, and the root's cost of 100 is not used.
example : (∑ v ∈ Finset.univ.erase (0 : Fin 3), cost v (parent v)) = 5 := by decide

private theorem in_arc_finset :
    Finset.univ.filter (fun e : Fin 3 × Fin 3 => (graph inArcs).hasEdge e.1 e.2 = true) =
      {(2, 1), (1, 0)} := by
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasEdge_eq_true, in_edge,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

example : (∑ e ∈ ({(2, 1), (1, 0)} : Finset (Fin 3 × Fin 3)), cost e.1 e.2) = 5 := by
  decide

-- A client of the cost identity: both representations of the same graph give the same sum.
example : (∑ v ∈ Finset.univ.erase (0 : Fin 3), cost v (parent v)) =
    ∑ e ∈ ({(2, 1), (1, 0)} : Finset (Fin 3 × Fin 3)), cost e.1 e.2 := by
  rw [parent_cost_eq_sum_arcs in_edge_iff_parent cost, in_arc_finset]

example : (∑ v ∈ Finset.univ.erase (0 : Fin 1), (fun _ _ : Fin 1 => (100 : Nat)) v v) = 0 := by
  decide

private def forestArcs : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]

private theorem forest_edge {u v : Fin 4} :
    (graph forestArcs).Edge u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := by
  simp only [edge_graph, forestArcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

-- Two disjoint arcs are two rooted components. All arcs strictly increase the vertex index.
example : IsBranching (graph forestArcs) (graph forestArcs) none := by
  apply isBranching_none_iff.mpr
  refine ⟨fun _ _ h => h, ?_, (isAcyclic_iff_no_directedCycle _).mpr ?_⟩
  · intro u v w hu hv
    symm
    rcases forest_edge.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [forest_edge] using hv
  · intro h
    obtain ⟨cycle, hcycle⟩ := h
    obtain ⟨hne, _, hchain, hclose, _⟩ := (directedCycleIn_iff _ _ _).mp hcycle
    have increases {u v : Fin 4} (edge : (graph forestArcs).Edge u v) : u < v := by
      rcases forest_edge.mp edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hir := increases hclose
    cases cycle with
    | nil => exact hne rfl
    | cons a rest =>
        cases rest with
        | nil => exact (lt_irrefl a) hir
        | cons b rest =>
            have hinc := hchain.imp (fun _ _ he => increases he)
            exact lt_asymm (hinc.rel_cons (List.getLast_mem (by simp))) hir

-- The same forest is not spanning from 0: vertex 2 is distinct from 0 and has no predecessor.
example : ¬ IsBranching (graph forestArcs) (graph forestArcs) (some 0) := by
  intro h
  have reaches := (isBranching_some_iff.mp h).2.2.2 (2 : Fin 4)
  rcases (reachable_iff_reflTransGen.mp reaches).cases_tail with heq | ⟨u, _, edge⟩
  · exact (by decide : (2 : Fin 4) ≠ 0) heq
  · simp [forest_edge] at edge

private def cycleArcs : List (Fin 3 × Fin 3) := [(1, 2), (2, 1)]

example : ¬ IsBranching (graph cycleArcs) (graph cycleArcs) none := by
  intro h
  apply (isAcyclic_iff_no_directedCycle _).mp (isBranching_none_iff.mp h).2.2
  refine ⟨[1, 2], (directedCycleIn_iff _ _ _).mpr ⟨by simp, by decide, ?_, ?_, ?_⟩⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, edge_graph]
    decide
  · exact edge_graph.mpr (by decide)
  · exact fun v _ => (graph cycleArcs).vertices_complete v

private theorem no_walk_to_root (n : Nat) (v : Fin 3) (hv : v ≠ 0)
    (walk : (graph cycleArcs).Walk n v 0) : False := by
  induction n generalizing v with
  | zero => exact hv (walk_zero_iff.mp walk)
  | succ n ih =>
      obtain ⟨w, step, tail⟩ := walk_succ_iff.mp walk
      refine ih w (fun hw => ?_) tail
      subst w
      simp [edge_graph, cycleArcs] at step

-- The two-cycle has an outgoing arc at each nonroot vertex but cannot reach 0.
example : ¬ IsBranching (graph cycleArcs).transpose (graph cycleArcs).transpose (some 0) := by
  intro h
  obtain ⟨n, walk⟩ := reachable_iff_exists_walk.mp ((isBranching_transpose_some_iff.mp h).2.2.2 1)
  exact no_walk_to_root n 1 (by decide) walk

private def twoParents : List (Fin 3 × Fin 3) := [(0, 2), (1, 2)]

example : ¬ IsBranching (graph twoParents) (graph twoParents) none := by
  intro h
  have hdegree := (isBranching_none_iff.mp h).2.1
  exact (by decide : (0 : Fin 3) ≠ 1)
    (hdegree 0 1 2 (edge_graph.mpr (by decide)) (edge_graph.mpr (by decide)))

end Cslib.Algorithms.Lean.ArborescenceTests
