/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SymmetricBestHits
public import Mathlib.Data.Fin.VecNotation

/-! # Tests for symmetric best-hit graphs and clusters of orthologous groups -/

@[expose] public section

open SimpleGraph Domains.Biology.ComputationalBiology.SymmetricBestHits

namespace DomainsTest.Biology.ComputationalBiology.SymmetricBestHits

/-! ### Best matches with distinct scores -/

/-- Three genes: gene `0` in genome `0`, genes `1` and `2` in genome `1`. -/
def genome3 : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Scores with `s 0 1 = 5` and `s 0 2 = 3`; every other score is `1`. -/
def score3 (u w : Fin 3) : ℕ :=
  if u = 0 ∧ w = 1 then 5 else if u = 0 ∧ w = 2 then 3 else 1

example : IsBestMatch genome3 score3 0 1 := by decide

-- Gene `2` scores below gene `1` against gene `0`.
example : ¬ IsBestMatch genome3 score3 0 2 := by decide

-- Genes of the same genome are never best matches of each other.
example : ¬ IsBestMatch genome3 score3 1 2 := by decide

-- Genome `0` has the single gene `0`, so it is the best match of genes `1` and `2` there.
example : IsBestMatch genome3 score3 1 0 ∧ IsBestMatch genome3 score3 2 0 := by decide

example : (symBetGraph genome3 score3).Adj 0 1 := by decide

-- `2` picks `0`, but `0` picks `1`, so the match is not symmetric.
example : ¬ (symBetGraph genome3 score3).Adj 0 2 := by decide

example : ¬ (symBetGraph genome3 score3).Adj 1 2 := by decide

example : genomeColoring genome3 score3 2 = 1 := rfl

example : genomeColoring genome3 score3 0 ≠ genomeColoring genome3 score3 1 := by decide

example : (symBetGraph genome3 score3).Colorable 2 := by
  simpa using colorable_symBetGraph genome3 score3

/-! ### Constant scores: complete multipartite graphs -/

/-- With one gene per genome and constant scores, every pair of genes is a symmetric best
match. -/
abbrev K (n : ℕ) : SimpleGraph (Fin n) := symBetGraph (id : Fin n → Fin n) fun _ _ => (0 : ℕ)

theorem K_adj {n : ℕ} {a b : Fin n} : (K n).Adj a b ↔ a ≠ b := by
  simp [K, symBetGraph, IsBestMatch, ne_comm]

theorem K_top_adj {n : ℕ} {a b : Fin n} (h : a ≠ b) : (⊤ : (K n).Subgraph).Adj a b :=
  Subgraph.top_adj.2 (K_adj.2 h)

-- With one gene per genome, the bounds give at most `3` edges and `1` triangle on three genes.
example : (K 3).edgeFinset.card ≤ 3 := by
  simpa using card_edgeFinset_symBetGraph_le (id : Fin 3 → Fin 3) (fun _ _ => (0 : ℕ))
    (p := 1) (by decide)

example : ((K 3).cliqueFinset 3).card ≤ 1 := by
  simpa using card_cliqueFinset_three_symBetGraph_le (id : Fin 3 → Fin 3)
    (fun _ _ => (0 : ℕ)) (p := 1) (by decide)

example : Fintype.card (Fin 3) ≤ Fintype.card (Fin 3) * 1 :=
  card_le_card_mul (id : Fin 3 → Fin 3) (by decide)

/-! ### `IsCOG` -/

/-- The whole graph on three genes is a triangle, hence triangularly connected. -/
theorem K3_top_isTriangularlyConnected : (⊤ : (K 3).Subgraph).IsTriangularlyConnected := by
  have h := Subgraph.isTriangularlyConnected_induce_of_isNClique (G := K 3)
    (t := Finset.univ) (by decide)
  have he : (⊤ : (K 3).Subgraph).induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) = ⊤ := by
    ext a b
    · simp
    · simp
  rwa [he] at h

/-- The whole graph on three genes is a COG. -/
theorem K3_top_isCOG : IsCOG (K 3) ⊤ := by
  refine ⟨⟨K3_top_isTriangularlyConnected, fun _ _ _ => le_top⟩, Finset.univ, ?_⟩
  rw [Subgraph.spanningCoe_top]
  decide

theorem K2_adj : (K 2).Adj 0 1 := K_adj.2 (by decide)

/-- On two genes the whole graph is the single edge `s(0, 1)`. -/
theorem K2_top_eq : (⊤ : (K 2).Subgraph) = (K 2).subgraphOfAdj K2_adj := by
  ext a b
  · simp only [Subgraph.verts_top, Set.mem_univ, subgraphOfAdj_verts, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_iff]
    omega
  · simp only [Subgraph.top_adj, subgraphOfAdj_adj, K_adj]
    revert a b
    decide

-- The single edge on two genes is maximal among the triangularly connected subgraphs, but it
-- contains no triangle, so it is not a COG.
example : Maximal Subgraph.IsTriangularlyConnected (⊤ : (K 2).Subgraph) ∧
    ¬ IsCOG (K 2) ⊤ := by
  refine ⟨⟨⟨?_, fun e he e' he' hne => ?_⟩, fun _ _ _ => le_top⟩, fun ⟨_, t, ht⟩ => ?_⟩
  · rw [K2_top_eq]
    exact Subgraph.subgraphOfAdj_connected _
  · rw [K2_top_eq, edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he he'
    exact absurd (he.trans he'.symm) hne
  · have h1 := ht.card_eq
    have h2 := Finset.card_le_univ t
    rw [Fintype.card_fin] at h2
    omega

-- An isolated gene: on one gene with no edge, the whole graph is maximal among the
-- triangularly connected subgraphs, but it contains no triangle, so it is not a COG.
example : Maximal Subgraph.IsTriangularlyConnected (⊤ : (⊥ : SimpleGraph (Fin 1)).Subgraph) ∧
    ¬ IsCOG (⊥ : SimpleGraph (Fin 1)) ⊤ := by
  refine ⟨⟨⟨?_, fun e he => ?_⟩, fun _ _ _ => le_top⟩, fun ⟨_, t, ht⟩ => ?_⟩
  · refine (Subgraph.connected_iff_forall_exists_walk_subgraph _).2 ⟨⟨0, trivial⟩, ?_⟩
    intro u v _ _
    obtain rfl : u = v := Subsingleton.elim u v
    exact ⟨Walk.nil, le_top⟩
  · simp at he
  · have h1 := ht.card_eq
    have h2 := Finset.card_le_univ t
    rw [Fintype.card_fin] at h2
    omega

-- Gene `2` of `genome3` has no symmetric best hit under `score3`; the subgraph on the isolated
-- gene `2` contains no triangle, so it is not a COG.
example : ¬ IsCOG (symBetGraph genome3 score3)
    ((⊤ : (symBetGraph genome3 score3).Subgraph).induce {2}) := by
  rintro ⟨-, t, ht⟩
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have h := ht.isClique (by simp) (by simp) hab
  rw [Subgraph.spanningCoe_adj, Subgraph.induce_adj] at h
  exact hab ((Set.mem_singleton_iff.1 h.1).trans (Set.mem_singleton_iff.1 h.2.1).symm)

-- On four genes, a triangle is triangularly connected but lies strictly inside the union of
-- two triangles that share an edge, so it is not maximal and not a COG.
example : ¬ IsCOG (K 4) ((⊤ : (K 4).Subgraph).induce
    ((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))) := by
  intro h
  have h₁ := Subgraph.isTriangularlyConnected_induce_of_isNClique (G := K 4)
    (t := {0, 1, 2}) (by decide)
  have h₂ := Subgraph.isTriangularlyConnected_induce_of_isNClique (G := K 4)
    (t := {1, 2, 3}) (by decide)
  have hU := h₁.sup h₂ (f := s(1, 2))
    (Subgraph.mem_edgeSet.2 ⟨by simp, by simp, K_top_adj (by decide)⟩)
    (Subgraph.mem_edgeSet.2 ⟨by simp, by simp, K_top_adj (by decide)⟩)
  have hle := h.1.2 hU le_sup_left
  have h3 : (3 : Fin 4) ∈ ((⊤ : (K 4).Subgraph).induce
      ((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))).verts :=
    hle.1 (Or.inr (by simp))
  simp at h3

end DomainsTest.Biology.ComputationalBiology.SymmetricBestHits
