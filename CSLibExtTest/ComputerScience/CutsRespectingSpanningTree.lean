/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.CutsRespectingSpanningTree
import Mathlib.Tactic.FinCases

/-!
# Tests for spanning-tree cut characterization

Uses the three-vertex path, with repeated and reversed multigraph edges, to test
nonempty boundaries, equality and complementation, and one- and two-edge deletion.
The two-edge case checks that the representative has exactly the middle vertex.
-/

namespace CSLibExtTest.ComputerScience.CutsRespectingSpanningTree

open Cslib.Algorithms.Lean.Karger
open MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

private def graph : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3

private def tree : graph.Subgraph := ⊤

private def state : State (Fin 3) :=
  ⟨[0, 1, 2], [(0, 1), (1, 0), (0, 1), (1, 2)]⟩

private def leftCut (v : Fin 3) : Bool := decide (v = 0)

private def middleCut (v : Fin 3) : Bool := decide (v = 1)

private lemma spanning :
    MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree tree := by
  have hs : tree.IsSpanning := by intro v; trivial
  refine ⟨hs, (tree.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mp ?_⟩
  rw [tree, SimpleGraph.Subgraph.spanningCoe_top]
  exact SimpleGraph.isTree_pathGraph_add_one 2

private lemma valid : state.Valid := by unfold State.Valid state; decide

private lemma all_vertices (v : Fin 3) : v ∈ state.verts := by
  fin_cases v <;> decide

private lemma edge_support (u v : Fin 3) :
    graph.Adj u v ↔ (u, v) ∈ state.edges ∨ (v, u) ∈ state.edges := by
  fin_cases u <;> fin_cases v <;> simp [graph, state, SimpleGraph.pathGraph_adj]

private lemma left_isCut : IsCut state leftCut := by decide

private lemma middle_isCut : IsCut state middleCut := by decide

private lemma complement_isCut : IsCut state (fun v => !(leftCut v)) := by decide

example : (boundary tree.spanningCoe leftCut).Nonempty :=
  (treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
    tree spanning state valid all_vertices edge_support).1 leftCut left_isCut

example : boundary tree.spanningCoe leftCut = boundary tree.spanningCoe leftCut :=
  ((treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
    tree spanning state valid all_vertices edge_support).2.1
      leftCut leftCut left_isCut left_isCut).mpr (Or.inl rfl)

example : boundary tree.spanningCoe leftCut =
    boundary tree.spanningCoe (fun v => !(leftCut v)) := by
  apply ((treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
    tree spanning state valid all_vertices edge_support).2.1
      leftCut _ left_isCut complement_isCut).mpr
  right
  funext v
  simp

example : boundary tree.spanningCoe leftCut ≠ boundary tree.spanningCoe middleCut := by
  intro hb
  rcases ((treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
    tree spanning state valid all_vertices edge_support).2.1
      leftCut middleCut left_isCut middle_isCut).mp hb with h | h
  · have := congrFun h 0
    simp [leftCut, middleCut] at this
  · have := congrFun h 2
    simp [leftCut, middleCut] at this

example : ∃ X : Fin 3 → Bool, IsCut state X ∧
    boundary tree.spanningCoe X = {s(0, 1)} ∧
    (∀ Y : Fin 3 → Bool, IsCut state Y → boundary tree.spanningCoe Y = {s(0, 1)} →
      Y = X ∨ Y = fun v => !(X v)) ∧
    ∃ C : (tree.spanningCoe.deleteEdges (↑({s(0, 1)} : Finset (Sym2 (Fin 3))) :
        Set (Sym2 (Fin 3)))).ConnectedComponent,
      {v : Fin 3 | X v = true} = C.supp ∧
      ∀ e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))),
        ∃ u ∈ C.supp, ∃ v : Fin 3, v ∉ C.supp ∧ e = s(u, v) := by
  apply (treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
    tree spanning state valid all_vertices edge_support).2.2 {s(0, 1)} ?_ (Or.inl (by simp))
  intro e he
  have : e = s(0, 1) := Finset.mem_singleton.mp he
  subst e
  change (SimpleGraph.pathGraph 3).Adj 0 1
  decide

example : ∃ X : Fin 3 → Bool, IsCut state X ∧
    boundary tree.spanningCoe X = {s(0, 1), s(1, 2)} ∧
    {v : Fin 3 | X v = true} = {1} ∧
    (∀ Y : Fin 3 → Bool, IsCut state Y →
      boundary tree.spanningCoe Y = {s(0, 1), s(1, 2)} →
      Y = X ∨ Y = fun v => !(X v)) := by
  classical
  let F : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
  have hF : (↑F : Set (Sym2 (Fin 3))) ⊆ tree.edgeSet := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · change (SimpleGraph.pathGraph 3).Adj 0 1
      decide
    · have : e = s(1, 2) := Finset.mem_singleton.mp he
      subst e
      change (SimpleGraph.pathGraph 3).Adj 1 2
      decide
  have hcard : F.card = 2 := by decide
  obtain ⟨X, hX, hb, hu, C, hs, hi⟩ :=
    (treeCut_characterization graph (SimpleGraph.isTree_pathGraph_add_one 2).connected
      tree spanning state valid all_vertices edge_support).2.2 F hF (Or.inr hcard)
  have hbot : tree.spanningCoe.deleteEdges (↑F : Set (Sym2 (Fin 3))) = ⊥ := by
    rw [tree, SimpleGraph.Subgraph.spanningCoe_top]
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [graph, F, SimpleGraph.pathGraph_adj]
  obtain ⟨u, huc, v, _, he⟩ := hi s(0, 1) (by simp [F])
  obtain ⟨u', huc', v', _, he'⟩ := hi s(1, 2) (by simp [F])
  have huu' : u = u' := by
    simpa only [hbot, SimpleGraph.reachable_bot] using C.reachable_of_mem_supp huc huc'
  have h01 : u = 0 ∨ u = 1 := by
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have h12 : u = 1 ∨ u = 2 := by
    rw [huu']
    rcases Sym2.eq_iff.mp he' with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hone : u = 1 := by rcases h01 with h | h <;> rcases h12 with h' | h' <;> omega
  have hsupport : C.supp = {1} := by
    ext w
    constructor
    · intro hw
      have hwu : w = u := by
        simpa only [hbot, SimpleGraph.reachable_bot] using C.reachable_of_mem_supp hw huc
      simp [hwu, hone]
    · intro hw
      have hw1 : w = 1 := Set.mem_singleton_iff.mp hw
      rw [hw1, ← hone]
      exact huc
  exact ⟨X, hX, hb, hs.trans hsupport, hu⟩

end CSLibExtTest.ComputerScience.CutsRespectingSpanningTree
