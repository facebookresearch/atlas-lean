/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the matching polynomial

The characteristic polynomials and edge counts below are computed directly from Mathlib's
definitions, independently of the matching polynomial API; the matching counts use the public
counting theorems. The triangle shows that the forest hypothesis cannot be dropped, and the path
on four vertices shows the forest identity counting a perfect matching.
-/

open Polynomial SimpleGraph

/-! ### What is counted as a matching -/

/-- A subgraph with an isolated vertex is not a matching, so it is not counted in `m 0`. -/
example : ¬ ((⊤ : SimpleGraph (Fin 2)).singletonSubgraph 0).IsMatching := by
  intro h
  obtain ⟨w, hw, -⟩ :=
    h (show (0 : Fin 2) ∈ ((⊤ : SimpleGraph (Fin 2)).singletonSubgraph 0).verts by simp)
  simp at hw

/-- The whole of `K₂` is a matching with one edge. -/
example : (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).IsMatching ∧
    (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).edgeSet.ncard = 1 := by
  refine ⟨fun v _ => ?_, ?_⟩
  · fin_cases v
    · exact ⟨1, by simp, fun w hw => by fin_cases w <;> simp_all⟩
    · exact ⟨0, by simp, fun w hw => by fin_cases w <;> simp_all⟩
  · rw [Subgraph.edgeSet_top, ← coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two]
    rfl

/-! ### Counting matchings -/

example {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = 0} = 1 :=
  G.card_isMatching_ncard_edgeSet_zero

/-- A matching of a graph with no edges has no edges, so `⊥` has no matching with an edge. -/
example (n k : ℕ) (hk : k ≠ 0) :
    Nat.card {M : (⊥ : SimpleGraph (Fin n)).Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} =
      0 := by
  have : IsEmpty
      {M : (⊥ : SimpleGraph (Fin n)).Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} := by
    refine ⟨fun ⟨M, _, hMk⟩ => hk ?_⟩
    have hE : M.edgeSet = ∅ := Set.subset_empty_iff.mp (by simpa using M.edgeSet_subset)
    rw [← hMk, hE, Set.ncard_empty]
  exact Nat.card_of_isEmpty

/-- Three vertices carry no matching with two edges. -/
example (G : SimpleGraph (Fin 3)) :
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = 2} = 0 :=
  G.card_isMatching_ncard_edgeSet_eq_zero_of_lt (by simp)

private theorem ncard_edgeSet_top_two : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rfl

private theorem ncard_edgeSet_top_three : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rfl

private theorem ncard_edgeSet_pathGraph_three : (pathGraph 3).edgeSet.ncard = 2 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

private theorem ncard_edgeSet_pathGraph_four : (pathGraph 4).edgeSet.ncard = 3 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- `K₃` has three matchings with one edge. -/
example : Nat.card {M : (⊤ : SimpleGraph (Fin 3)).Subgraph // M.IsMatching ∧
    M.edgeSet.ncard = 1} = 3 := by
  rw [card_isMatching_ncard_edgeSet_one, ncard_edgeSet_top_three]

/-! ### Matching polynomials of small graphs -/

private theorem matchingPolynomial_top_two :
    (⊤ : SimpleGraph (Fin 2)).matchingPolynomial = X ^ 2 - 1 := by
  rw [matchingPolynomial_eq_sum_range _ (n := 2) (by simp), Finset.sum_range_succ,
    Finset.sum_range_one, card_isMatching_ncard_edgeSet_zero, card_isMatching_ncard_edgeSet_one,
    ncard_edgeSet_top_two]
  simp
  ring

private theorem matchingPolynomial_top_three :
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial = X ^ 3 - 3 * X := by
  rw [matchingPolynomial_eq_sum_range _ (n := 2) (by simp), Finset.sum_range_succ,
    Finset.sum_range_one, card_isMatching_ncard_edgeSet_zero, card_isMatching_ncard_edgeSet_one,
    ncard_edgeSet_top_three]
  simp
  ring

private theorem matchingPolynomial_pathGraph_three :
    (pathGraph 3).matchingPolynomial = X ^ 3 - 2 * X := by
  rw [matchingPolynomial_eq_sum_range _ (n := 2) (by simp), Finset.sum_range_succ,
    Finset.sum_range_one, card_isMatching_ncard_edgeSet_zero, card_isMatching_ncard_edgeSet_one,
    ncard_edgeSet_pathGraph_three]
  simp
  ring

/-- The edgeless graph on `n` vertices has matching polynomial `X ^ n`. -/
private theorem matchingPolynomial_bot (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).matchingPolynomial = X ^ n := by
  rw [matchingPolynomial_eq_sum_range _ (n := n / 2 + 1) (by simp), Finset.sum_eq_single 0]
  · rw [card_isMatching_ncard_edgeSet_zero]
    simp
  · intro k _ hk
    have : IsEmpty
        {M : (⊥ : SimpleGraph (Fin n)).Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} := by
      refine ⟨fun ⟨M, _, hMk⟩ => hk ?_⟩
      have hE : M.edgeSet = ∅ := Set.subset_empty_iff.mp (by simpa using M.edgeSet_subset)
      rw [← hMk, hE, Set.ncard_empty]
    rw [Nat.card_of_isEmpty]
    simp
  · simp

example : (⊤ : SimpleGraph (Fin 3)).matchingPolynomial.coeff 1 = -3 := by
  rw [matchingPolynomial_top_three]
  simp [coeff_X]

example : (⊤ : SimpleGraph (Fin 3)).matchingPolynomial.coeff (Fintype.card (Fin 3) - 2 * 1) =
    -3 := by
  rw [coeff_matchingPolynomial _ (by simp), card_isMatching_ncard_edgeSet_one,
    ncard_edgeSet_top_three]
  rfl

example : (⊤ : SimpleGraph (Fin 3)).matchingPolynomial.Monic ∧
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial.natDegree = 3 :=
  ⟨matchingPolynomial_monic _, natDegree_matchingPolynomial _⟩

/-! ### Characteristic polynomials, computed independently -/

private theorem charpoly_top_two :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpoly = X ^ 2 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp
  ring

private theorem charpoly_top_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly = X ^ 3 - 3 * X - 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp
  ring

private theorem charpoly_pathGraph_three :
    ((pathGraph 3).adjMatrix ℤ).charpoly = X ^ 3 - 2 * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [pathGraph_adj]
  ring

/-! ### The forest identity -/

/-- `K₂` is a forest; the identity agrees with the two direct computations. -/
example : (⊤ : SimpleGraph (Fin 2)).matchingPolynomial =
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpoly := by
  rw [matchingPolynomial_top_two, charpoly_top_two]

example : (⊤ : SimpleGraph (Fin 2)).matchingPolynomial =
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpoly :=
  (IsAcyclic.of_card_le_two (by simp)).matchingPolynomial_eq_charpoly

/-- The path on three vertices is a tree. -/
private theorem isAcyclic_pathGraph_three : (pathGraph 3).IsAcyclic := by
  refine (isTree_iff_connected_and_card.mpr ⟨connected_pathGraph_add_one 2, ?_⟩).isAcyclic
  rw [Nat.card_coe_set_eq, ncard_edgeSet_pathGraph_three, Nat.card_eq_fintype_card,
    Fintype.card_fin]

example : (pathGraph 3).matchingPolynomial = ((pathGraph 3).adjMatrix ℤ).charpoly := by
  rw [matchingPolynomial_pathGraph_three, charpoly_pathGraph_three]

example : (pathGraph 3).matchingPolynomial = ((pathGraph 3).adjMatrix ℤ).charpoly :=
  isAcyclic_pathGraph_three.matchingPolynomial_eq_charpoly

/-- The edgeless graph: both sides are `X ^ n`. -/
example (n : ℕ) : (⊥ : SimpleGraph (Fin n)).matchingPolynomial =
    ((⊥ : SimpleGraph (Fin n)).adjMatrix ℤ).charpoly := by
  rw [matchingPolynomial_bot, adjMatrix_bot, Matrix.charpoly_zero, Fintype.card_fin]

example (n : ℕ) : (⊥ : SimpleGraph (Fin n)).matchingPolynomial =
    ((⊥ : SimpleGraph (Fin n)).adjMatrix ℤ).charpoly :=
  isAcyclic_bot.matchingPolynomial_eq_charpoly

/-- For the triangle the two polynomials differ in the constant term (`0` against `-2`), so the
forest hypothesis cannot be dropped; by the forest identity, `K₃` is not a forest. -/
example : (⊤ : SimpleGraph (Fin 3)).matchingPolynomial ≠
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly := by
  rw [matchingPolynomial_top_three, charpoly_top_three]
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

example : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := fun h => by
  have := h.matchingPolynomial_eq_charpoly
  rw [matchingPolynomial_top_three, charpoly_top_three] at this
  have := congrArg (fun p : ℤ[X] => p.coeff 0) this
  simp at this

/-! ### Counting perfect matchings with the forest identity -/

private theorem isAcyclic_pathGraph_four : (pathGraph 4).IsAcyclic := by
  refine (isTree_iff_connected_and_card.mpr ⟨connected_pathGraph_add_one 3, ?_⟩).isAcyclic
  rw [Nat.card_coe_set_eq, ncard_edgeSet_pathGraph_four, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem charpoly_pathGraph_four :
    ((pathGraph 4).adjMatrix ℤ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [Matrix.charpoly]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pathGraph_adj, Fin.succAbove]
  ring

/-- The constant term of the characteristic polynomial of the path on four vertices counts its
perfect matchings: there is exactly one. -/
example : Nat.card {M : (pathGraph 4).Subgraph // M.IsMatching ∧ M.edgeSet.ncard = 2} = 1 := by
  have h := (pathGraph 4).coeff_matchingPolynomial (k := 2) (by simp)
  rw [isAcyclic_pathGraph_four.matchingPolynomial_eq_charpoly, charpoly_pathGraph_four] at h
  simp at h
  exact_mod_cast h.symm
