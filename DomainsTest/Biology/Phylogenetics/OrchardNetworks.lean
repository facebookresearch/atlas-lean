/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.OrchardNetworks

/-! # Cherry and reticulated-cherry picks on finite networks -/

open WantedExt.Biology.OrchardNetworksWanted

namespace DomainsTest.Biology.Phylogenetics.OrchardNetworks

private def fixture {n : ℕ} (root : Fin n) (taxa : Finset (Fin n))
    (edges : Finset (Fin n × Fin n)) : NetworkData (Fin n) (Fin n) where
  vertices := Finset.univ
  graph := ⟨fun a b => (a, b) ∈ edges⟩
  root := root
  taxa := taxa
  label v := if v ∈ taxa then some v else none

private theorem indegree_from_edges {n : ℕ} {X : Type*} (N : NetworkData (Fin n) X)
    (e : Finset (Fin n × Fin n)) (h : ∀ a b, N.graph.Adj a b ↔ (a, b) ∈ e) (v : Fin n) :
    indegree N v = (Finset.univ.filter fun u => (u, v) ∈ e).card := by
  classical
  apply congrArg Finset.card
  ext u
  exact (Digraph.mem_parentsOf.trans (h u v)).trans
    ⟨fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, fun he => (Finset.mem_filter.mp he).2⟩

private theorem outdegree_from_edges {n : ℕ} {X : Type*} (N : NetworkData (Fin n) X)
    (e : Finset (Fin n × Fin n)) (h : ∀ a b, N.graph.Adj a b ↔ (a, b) ∈ e) (v : Fin n) :
    outdegree N v = (Finset.univ.filter fun w => (v, w) ∈ e).card := by
  classical
  apply congrArg Finset.card
  ext w
  constructor <;> intro he
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h v w).mp (Finset.mem_filter.mp he).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h v w).mpr (Finset.mem_filter.mp he).2⟩

private theorem in_fixture {n : ℕ} (r : Fin n) (s : Finset (Fin n))
    (e : Finset (Fin n × Fin n)) (v : Fin n) : indegree (fixture r s e) v =
      (Finset.univ.filter fun u => (u, v) ∈ e).card :=
  indegree_from_edges _ _ (fun _ _ => Iff.rfl) _

private theorem out_fixture {n : ℕ} (r : Fin n) (s : Finset (Fin n))
    (e : Finset (Fin n × Fin n)) (v : Fin n) : outdegree (fixture r s e) v =
      (Finset.univ.filter fun w => (v, w) ∈ e).card :=
  outdegree_from_edges _ _ (fun _ _ => Iff.rfl) _

private theorem acyclic_fixture {n : ℕ} (r : Fin n) (s : Finset (Fin n))
    (e : Finset (Fin n × Fin n)) (h : ∀ a b, (a, b) ∈ e → a < b) :
    (fixture r s e).graph.IsAcyclic := by
  have f {a b : Fin n} (hp : Relation.TransGen (fixture r s e).graph.Adj a b) : a < b := by
    induction hp with
    | single he => exact h _ _ he
    | tail _ he ih => exact ih.trans (h _ _ he)
  exact fun a p => (lt_irrefl a) (f p)

-- A ternary fork: deleting any one of its three leaf children leaves the other two.
private def fan := fixture (0 : Fin 5) {2, 3, 4} {(0, 1), (1, 2), (1, 3), (1, 4)}

example : IsNetwork fan := by
  refine ⟨acyclic_fixture _ _ _ (by decide), ?_⟩
  simp only [fan, IsTreeNode, IsReticulation, IsLeaf, in_fixture, out_fixture]
  simp only [fixture, ExistsUnique]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

example : ¬ IsBinary fan := by
  intro h
  have ht : IsTreeNode fan 1 := by
    simp only [IsTreeNode, fan, in_fixture, out_fixture]
    decide
  have hd := h.2 1 (Or.inl ht)
  simp only [fan, in_fixture, out_fixture] at hd
  revert hd
  decide

private theorem fan_cherries : IsCherry fan 2 3 ∧ IsCherry fan 4 2 := by
  simp only [IsCherry, IsLeaf, fan, in_fixture, out_fixture]
  simp only [fixture]
  decide

-- The ternary fork becomes binary after this deletion, so no suppression is needed.
example : Reduces fan 2 3 (deleteLeaf fan 2) := by
  refine ⟨_, Or.inl ⟨fan_cherries.1, rfl⟩, .refl, ?_⟩
  let edges : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 3), (1, 4)}
  have edges_eq : ∀ a b, (deleteLeaf fan 2).graph.Adj a b ↔ (a, b) ∈ edges := by
    simp only [deleteLeaf, fan, fixture, edges]
    decide
  have normal : ∀ v,
      ¬ (indegree (deleteLeaf fan 2) v = 1 ∧ outdegree (deleteLeaf fan 2) v = 1) := by
    simp only [indegree_from_edges _ edges edges_eq, outdegree_from_edges _ edges edges_eq]
    dsimp only [edges]
    decide
  exact fun v _ => normal v

example : (deleteLeaf fan 2).taxa = {3, 4} := by
  classical
  ext v
  simp only [deleteLeaf, Finset.mem_filter, fan, fixture, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, ite_eq_iff, Option.some.injEq]
  grind

-- Two tree nodes, each with its own leaf, feed the same reticulation above leaf 5.
private def diamond := fixture (0 : Fin 8) {5, 6, 7}
  {(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (2, 6), (3, 7)}

example : IsNetwork diamond := by
  refine ⟨acyclic_fixture _ _ _ (by decide), ?_⟩
  simp only [diamond, IsTreeNode, IsReticulation, IsLeaf, in_fixture, out_fixture]
  simp only [fixture, ExistsUnique]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem diamond_cherries :
    IsReticulatedCherry diamond 5 6 ∧ IsReticulatedCherry diamond 5 7 := by
  simp only [IsReticulatedCherry, IsLeaf, IsReticulation, diamond, in_fixture, out_fixture]
  simp only [fixture]
  decide

example : (deleteArc diamond 2 4).taxa = diamond.taxa ∧
    ¬ (deleteArc diamond 2 4).graph.Adj 2 4 ∧ (deleteArc diamond 2 4).graph.Adj 3 4 := by
  refine ⟨rfl, fun h => h.2 ⟨rfl, rfl⟩, ?_⟩
  simp only [deleteArc, diamond, fixture]
  decide

-- Cutting one of the two reticulation arcs leaves two unary vertices to suppress.
example : Reduces diamond 5 6 (suppress (suppress (deleteArc diamond 2 4) 2 1 6) 4 3 5) := by
  let K := deleteArc diamond 2 4
  let P := suppress K 2 1 6
  let M := suppress P 4 3 5
  let kEdges : Finset (Fin 8 × Fin 8) := {(0, 1), (1, 2), (1, 3), (3, 4), (4, 5), (2, 6), (3, 7)}
  let pEdges : Finset (Fin 8 × Fin 8) := {(0, 1), (1, 3), (1, 6), (3, 4), (4, 5), (3, 7)}
  let mEdges : Finset (Fin 8 × Fin 8) := {(0, 1), (1, 3), (1, 6), (3, 5), (3, 7)}
  have hk : ∀ a b, K.graph.Adj a b ↔ (a, b) ∈ kEdges := by
    simp only [K, kEdges, deleteArc, diamond, fixture]
    decide
  have hp : ∀ a b, P.graph.Adj a b ↔ (a, b) ∈ pEdges := by
    simp only [P, K, pEdges, suppress, deleteArc, diamond, fixture]
    decide
  have hm : ∀ a b, M.graph.Adj a b ↔ (a, b) ∈ mEdges := by
    simp only [M, P, K, mEdges, suppress, deleteArc, diamond, fixture]
    decide
  have s₁ : SuppressionStep K P := by
    refine ⟨2, 1, 6, Finset.mem_univ _, ?_, ?_, (hk _ _).mpr (by decide),
      (hk _ _).mpr (by decide), by decide, rfl⟩
    · rw [indegree_from_edges _ _ hk]; decide
    · rw [outdegree_from_edges _ _ hk]; decide
  have s₂ : SuppressionStep P M := by
    refine ⟨4, 3, 5, ?_, ?_, ?_, (hp _ _).mpr (by decide), (hp _ _).mpr (by decide),
      by decide, rfl⟩
    · simp [P, suppress, K, deleteArc, diamond, fixture]
    · rw [indegree_from_edges _ _ hp]; decide
    · rw [outdegree_from_edges _ _ hp]; decide
  refine ⟨K, Or.inr ⟨diamond_cherries.1, 4, 2, ?_, ?_, ?_, ?_, rfl⟩,
    (Relation.ReflTransGen.single s₁).tail s₂, ?_⟩
  · simp only [IsReticulation, diamond, in_fixture, out_fixture]; decide
  · change ((4, 5) : Fin 8 × Fin 8) ∈ _; decide
  · change ((2, 6) : Fin 8 × Fin 8) ∈ _; decide
  · change ((2, 4) : Fin 8 × Fin 8) ∈ _; decide
  · have hn : ∀ v, ¬ (indegree M v = 1 ∧ outdegree M v = 1) := by
      simp only [indegree_from_edges _ _ hm, outdegree_from_edges _ _ hm, mEdges]
      decide
    exact fun v _ => hn v

end DomainsTest.Biology.Phylogenetics.OrchardNetworks
