/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Chordal.MaximalCliques

open SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.Chordal (IsChordal)
open MathlibExt.Combinatorics.SimpleGraph.ChordalPerfection
  (IsPerfectElimOrdering isChordal_of_isPerfectElimOrdering)

-- Use exhaustive kernel computation for clique predicates on the test graphs.
private def decidableMaximalClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    Decidable (Maximal (fun T : Finset V ↦ G.IsClique (T : Set V)) K) :=
  decidable_of_iff
    (G.IsClique (K : Set V) ∧ ∀ T : Finset V, G.IsClique (T : Set V) → K ⊆ T → T ⊆ K)
    Iff.rfl

private def pathThree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun i j ↦ i.val + 1 = j.val)

private instance : DecidableRel pathThree.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 3 ↦ i.val + 1 = j.val)).Adj)

private theorem pathThree_chordal : IsChordal pathThree := by
  apply isChordal_of_isPerfectElimOrdering pathThree Fin.val
  have later_adjacent : ∀ i j k : Fin 3,
      i ≤ j → i ≤ k → pathThree.Adj i j → pathThree.Adj i k → j ≠ k → pathThree.Adj j k := by
    decide
  exact ⟨Fin.val_injective, fun v x y hx hy hne ↦
    later_adjacent v x.val y.val x.property y.property hx hy (fun h ↦ hne (Subtype.ext h))⟩

open scoped Classical in
-- Apply the headline to a chordal graph with two distinct maximal cliques.
private theorem pathThree_count_le : (Finset.univ.filter (fun K : Finset (Fin 3) ↦
    Maximal (fun T : Finset (Fin 3) ↦ pathThree.IsClique (T : Set (Fin 3))) K)).card ≤ 3 := by
  simpa only [Fintype.card_fin] using card_maximalCliques_le_of_isChordal pathThree_chordal

open scoped Classical in
private theorem pathThree_count : (Finset.univ.filter (fun K : Finset (Fin 3) ↦
    Maximal (fun T : Finset (Fin 3) ↦ pathThree.IsClique (T : Set (Fin 3))) K)).card = 2 := by
  rw [← Finset.filter_congr_decidable _ _ (decidableMaximalClique pathThree)]
  decide

-- Prescribing the edge {0, 1} as the suffix forces vertex 2 to be eliminated first.
private theorem pathThree_suffix : ∃ e : Fin 3 ≃ Fin 3, IsPerfectElimOrdering pathThree (fun v ↦ (e.symm v).val) ∧
    e 0 = 2 := by
  have hC : pathThree.IsMaximumClique ({0, 1} : Finset (Fin 3)) := by
    refine ⟨by decide, ?_⟩
    exact (by decide : ∀ T : Finset (Fin 3), pathThree.IsClique (T : Set (Fin 3)) →
      T.card ≤ ({0, 1} : Finset (Fin 3)).card)
  obtain ⟨e, hpeo, hsuffix⟩ := exists_isPerfectElimOrdering_with_maximumClique_suffix pathThree_chordal hC
  have houtside : e 0 ∉ ({0, 1} : Finset (Fin 3)) :=
    fun h ↦ (by decide : ¬ Fintype.card (Fin 3) - ({0, 1} : Finset (Fin 3)).card ≤ (0 : Fin 3).val)
      ((hsuffix 0).mp h)
  have hother : ∀ v : Fin 3, v ∉ ({0, 1} : Finset (Fin 3)) → v = 2 := by decide
  exact ⟨e, hpeo, hother _ houtside⟩

private def completeBipartite : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j ↦ i.val < 2 ∧ 2 ≤ j.val)

private instance : DecidableRel completeBipartite.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 5 ↦ i.val < 2 ∧ 2 ≤ j.val)).Adj)

open scoped Classical in
-- The six edges of K₂,₃ are its six maximal cliques, exceeding its five vertices.
private theorem completeBipartite_count : (Finset.univ.filter (fun K : Finset (Fin 5) ↦
    Maximal (fun T : Finset (Fin 5) ↦ completeBipartite.IsClique (T : Set (Fin 5))) K)).card = 6 := by
  rw [← Finset.filter_congr_decidable _ _ (decidableMaximalClique completeBipartite)]
  decide

open scoped Classical in
-- The empty graph on no vertices has the empty clique as its unique maximal clique.
private theorem empty_count : (Finset.univ.filter (fun K : Finset (Fin 0) ↦
    Maximal (fun T : Finset (Fin 0) ↦ (⊥ : SimpleGraph (Fin 0)).IsClique (T : Set (Fin 0))) K)).card =
      1 := by
  rw [← Finset.filter_congr_decidable _ _ (decidableMaximalClique (⊥ : SimpleGraph (Fin 0)))]
  decide
