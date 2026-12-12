/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SymmetricBestHitTriangular
import Mathlib.Data.Fin.VecNotation

/-! # COGs in a five-gene bowtie and extremal symmetric best-hit graphs -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open SimpleGraph Domains.Biology.ComputationalBiology.SymmetricBestHits
open Domains.Biology.ComputationalBiology.SymmetricBestHitTriangular

namespace DomainsTest.Biology.ComputationalBiology.SymmetricBestHitTriangular

private def genome : Fin 5 → Fin 3 := ![0, 1, 2, 1, 0]

private def score (a b : Fin 5) : ℕ :=
  if (a ≤ 2 ∧ b ≤ 2) ∨ (2 ≤ a ∧ 2 ≤ b) then 1 else 0

private abbrev bowtie := symBetGraph genome score
private abbrev leftWing : Finset (Fin 5) := {0, 1, 2}
private abbrev rightWing : Finset (Fin 5) := {2, 3, 4}

private theorem triangles (t : Finset (Fin 5)) (ht : bowtie.IsNClique 3 t) :
    t = leftWing ∨ t = rightWing := by
  revert t
  decide

private theorem single_wing_path {C : bowtie.Subgraph} {k : ℕ} {T : Fin (k + 1) → Finset (Fin 5)}
    (hT : C.spanningCoe.IsTrianglePath T) : k = 0 := by
  by_contra hk
  let j : Fin (k + 1) := ⟨1, by omega⟩
  have hs := sharesOneEdge_iff.mp (hT.sharesOneEdge 0 j rfl)
  have wing (i) := triangles (T i) ((hT.isNClique i).mono (Subgraph.spanningCoe_le C))
  rcases wing 0 with h | h <;> rcases wing j with h' | h' <;>
    rw [h, h'] at hs <;> revert hs <;> decide

-- The COGs containing the two concrete triangles share gene 2, but have no common edge.
example : ∃ L R : bowtie.Subgraph, IsCOG bowtie L ∧ IsCOG bowtie R ∧
    L.spanningCoe.IsNClique 3 leftWing ∧ R.spanningCoe.IsNClique 3 rightWing ∧
    (2 : Fin 5) ∈ L.verts ∩ R.verts ∧ L ≠ R ∧ Disjoint L.edgeSet R.edgeSet := by
  obtain ⟨L, ⟨hL, lt⟩, _⟩ := existsUnique_isCOG_of_isNClique (G := bowtie)
    (t := leftWing) (by decide)
  obtain ⟨R, ⟨hR, rt⟩, _⟩ := existsUnique_isCOG_of_isNClique (G := bowtie)
    (t := rightWing) (by decide)
  have ladj {a b : Fin 5} (ha : a ∈ leftWing) (hb : b ∈ leftWing) (h : a ≠ b) : L.Adj a b :=
    lt.isClique ha hb h
  have radj {a b : Fin 5} (ha : a ∈ rightWing) (hb : b ∈ rightWing) (h : a ≠ b) : R.Adj a b :=
    rt.isClique ha hb h
  have hc : (2 : Fin 5) ∈ L.verts ∩ R.verts :=
    ⟨L.edge_vert (ladj (b := 0) (by decide) (by decide) (by decide)),
     R.edge_vert (radj (b := 4) (by decide) (by decide) (by decide))⟩
  have hne : L ≠ R := by
    rintro rfl
    obtain ⟨k, T, hT, h0, hk⟩ := hL.1.1.2 s(0, 1)
      (Subgraph.mem_edgeSet.mpr (ladj (by decide) (by decide) (by decide))) s(3, 4)
      (Subgraph.mem_edgeSet.mpr (radj (by decide) (by decide) (by decide))) (by decide)
    obtain rfl := single_wing_path hT
    have h0' := (isEdgeOn_mk.mp h0).2.1
    have h4 : (4 : Fin 5) ∈ T 0 := (isEdgeOn_mk.mp hk).2.2
    have h04 := ((hT.isNClique 0).mono (Subgraph.spanningCoe_le L)).isClique h0' h4
      (by decide : (0 : Fin 5) ≠ 4)
    exact (by decide : ¬ bowtie.Adj 0 4) h04
  exact ⟨L, R, hL, hR, lt, rt, hc, hne,
    Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected hL.1 hR.1 hne⟩

-- Here every edge is on a triangle: the COG edge sum reaches all six edges.
example : (∑ C ∈ cogs bowtie, C.edgeSet.ncard) = 6 := by
  have cover : {e : Sym2 (Fin 5) | ∃ t, bowtie.IsNClique 3 t ∧ IsEdgeOn t e} =
      (bowtie.edgeFinset : Set (Sym2 (Fin 5))) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      change (∃ t, bowtie.IsNClique 3 t ∧ IsEdgeOn t s(a, b)) ↔ s(a, b) ∈ bowtie.edgeFinset
      simp only [isEdgeOn_mk]
      revert a b
      decide
  rw [sum_cog_edges_eq, cover, Set.ncard_coe_finset]
  decide

-- Repetition gives an edge-sharing walk, not a path with exactly one shared edge per step.
example : IsEdgeOn leftWing s(0, 1) ∧ bowtie.IsNClique 3 leftWing ∧
    ¬ bowtie.IsTrianglePath ![leftWing, leftWing] := by
  refine ⟨isEdgeOn_mk.mpr ⟨by decide, by decide, by decide⟩, by decide, fun h => ?_⟩
  have hs := sharesOneEdge_iff.mp (h.sharesOneEdge 0 1 rfl)
  revert hs
  decide

-- The single edge between two singleton genomes belongs to no COG.
private abbrev pairGraph := symBetGraph (id : Fin 2 → Fin 2) fun _ _ => (0 : ℕ)

example : (∑ C ∈ cogs pairGraph, C.edgeSet.ncard) = 0 ∧ pairGraph.edgeFinset.card = 1 := by
  refine ⟨?_, by decide⟩
  rw [sum_cog_edges_eq]
  have h : {e : Sym2 (Fin 2) | ∃ t, pairGraph.IsNClique 3 t ∧ IsEdgeOn t e} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨t, ht, _⟩
    have hc := ht.card_eq
    have hb := Finset.card_le_univ t
    rw [Fintype.card_fin] at hb
    omega
  simp [h]

-- With two genes in each of three genomes and all scores tied, the counts attain all three bounds.
private abbrev tripartite := symBetGraph (Prod.fst : Fin 3 × Bool → Fin 3) fun _ _ => (0 : ℕ)

example : Fintype.card (Fin 3 × Bool) = 6 ∧ tripartite.edgeFinset.card = 12 ∧
    (tripartite.cliqueFinset 3).card = 8 := by decide

example : (∑ C ∈ cogs tripartite, C.edgeSet.ncard) ≤ 12 := by
  have h := symBet_counts (Prod.fst : Fin 3 × Bool → Fin 3) (fun _ _ => (0 : ℕ))
    (p := 2) (by decide)
  exact h.2.2.1.trans h.2.2.2.1

-- The bundled theorem, applied to the bowtie: at most two genes per genome, and each of the two
-- wing triangles lies in exactly one COG.
example : (∃! C : bowtie.Subgraph, IsCOG bowtie C ∧ C.spanningCoe.IsNClique 3 leftWing) ∧
    ∃! C : bowtie.Subgraph, IsCOG bowtie C ∧ C.spanningCoe.IsNClique 3 rightWing := by
  have h := symBet_cogs_and_counts genome score (p := 2) (by decide)
  exact ⟨h.2.2.2.2.2.2.2 leftWing (by decide), h.2.2.2.2.2.2.2 rightWing (by decide)⟩

-- Its edge bound, for two genes in each of three genomes with all scores tied.
example : (symBetGraph (Prod.fst : Fin 3 × Bool → Fin 3) fun _ _ => (0 : ℕ)).edgeFinset.card ≤
    (Fintype.card (Fin 3)).choose 2 * 2 ^ 2 :=
  (symBet_cogs_and_counts (Prod.fst : Fin 3 × Bool → Fin 3) (fun _ _ => (0 : ℕ)) (p := 2)
    (by decide)).2.2.1

end DomainsTest.Biology.ComputationalBiology.SymmetricBestHitTriangular
