/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.LineGraphEdgePairing
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! Examples distinguishing the base graph, the line graph, and componentwise parity. -/

namespace MathlibExt.Combinatorics.Matching.EdgePairingTests

open SimpleGraph Finset

private theorem complete_count (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [Set.ncard_eq_toFinset_card']
  exact card_edgeFinset_top_eq_card_choose_two.trans (by simp)

-- A triangle has three edges. Pair two; there is no perfect line-graph matching.
example : matchingNum (⊤ : SimpleGraph (Fin 3)).lineGraph = 1 ∧
    ¬ ∃ M : (⊤ : SimpleGraph (Fin 3)).lineGraph.Subgraph, M.IsPerfectMatching := by
  rw [matchingNum_lineGraph_of_connected connected_top,
    lineGraph_hasPerfectMatching_iff_of_connected connected_top, complete_count]
  decide

-- The one unpaired triangle edge can be made incident to any chosen vertex.
example (r : Fin 3) : ∃ M : (⊤ : SimpleGraph (Fin 3)).lineGraph.Subgraph, M.IsMatching ∧
    M.vertsᶜ.ncard = 1 ∧ ∀ e ∉ M.verts, r ∈ (e : Sym2 (Fin 3)) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have connected : G.Connected := connected_top
  let _ := connected.preconnected.subsingleton_connectedComponent
  let c := G.connectedComponentMk r
  obtain ⟨M,hm,parity,atRoot⟩ := exists_lineGraphPairing_at_roots (G := G) (fun _ => r)
    (fun k => (k.mem_supp_iff r).mpr (Subsingleton.elim _ _))
  refine ⟨M,hm,?_,atRoot⟩
  have comp : ∀ e : G.edgeSet, edgeComponent G e = c := fun _ => Subsingleton.elim _ _
  have univ : {e : G.edgeSet | edgeComponent G e = c} = Set.univ := Set.eq_univ_of_forall comp
  have eq : {e : G.edgeSet | edgeComponent G e = c ∧ e ∉ M.verts} = M.vertsᶜ := by
    ext e; exact and_iff_right (comp e)
  have h := parity c
  rw [eq,componentEdgeCount,univ,Set.ncard_univ,Nat.card_coe_set_eq,complete_count] at h
  exact h

-- The six edges of K₄ do pair perfectly. K₁ has the empty perfect pairing.
example : (∃ M : (⊤ : SimpleGraph (Fin 4)).lineGraph.Subgraph, M.IsPerfectMatching) ∧
    (∃ M : (⊤ : SimpleGraph (Fin 1)).lineGraph.Subgraph, M.IsPerfectMatching) := by
  simp only [lineGraph_hasPerfectMatching_iff_of_connected connected_top, complete_count]; decide

-- Two separate K₂ components and an isolated vertex: the total is even but no pair exists.
private def separate : SimpleGraph (Fin 5) := fromEdgeSet {s(0,1), s(2,3)}

private theorem separate_edges : separate.edgeSet = {s(0,1),s(2,3)} := by
  rw [separate, edgeSet_fromEdgeSet]; ext e
  constructor
  · exact fun h => h.1
  · rintro h; refine ⟨h,?_⟩
    rcases h with rfl | h
    · decide
    · obtain rfl : e = s(2,3) := h; decide

private theorem isolated_edges (i j : separate.edgeSet) : ¬ separate.lineGraph.Adj i j := by
  rw [lineGraph_adj_iff_exists]; rintro ⟨ne,v,hi,hj⟩
  have edges (e : Sym2 (Fin 5)) : e ∈ separate.edgeSet → e ∈ ({s(0,1),s(2,3)} : Set _) := by
    rw [separate_edges]; exact id
  have a := edges _ i.prop; have b := edges _ j.prop
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a b
  rcases a with a | a <;> rcases b with b | b
  · exact ne (Subtype.ext (a.trans b.symm))
  · rw [a] at hi; rw [b] at hj; simp only [Sym2.mem_iff] at hi hj; omega
  · rw [a] at hi; rw [b] at hj; simp only [Sym2.mem_iff] at hi hj; omega
  · exact ne (Subtype.ext (a.trans b.symm))

example : separate.edgeSet.ncard = 2 ∧ matchingNum separate.lineGraph = 0 ∧
    ¬ ∃ M : separate.lineGraph.Subgraph, M.IsPerfectMatching := by
  have two : separate.edgeSet.ncard = 2 := by
    rw [separate_edges, Set.ncard_pair]; decide
  refine ⟨two, ?_, ?_⟩
  · obtain ⟨M,hm⟩ := exists_maximum_matching separate.lineGraph
    rw [← hm.ncard_eq_matchingNum]
    have empty : M.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun e => Sym2.ind (fun a b h => isolated_edges a b (M.adj_sub h)) e)
    simp [empty]
  · rintro ⟨M,hm,span⟩
    let e : separate.edgeSet := ⟨s(0,1),by rw [separate_edges]; simp⟩
    obtain ⟨j,hj,_⟩ := hm (span e); exact isolated_edges e j (M.adj_sub hj)

-- Arbitrary *vertices* may host the odd leftover. Not every *edge* can be left over:
-- in the three-edge path, leaving its middle edge would pair its two nonincident ends.
private def chain : SimpleGraph (Fin 4) := fromEdgeSet {s(0,1),s(1,2),s(2,3)}
private def left : chain.edgeSet :=
  ⟨s(0,1),by rw [chain, edgeSet_fromEdgeSet]; exact ⟨by simp,by decide⟩⟩
private def right : chain.edgeSet :=
  ⟨s(2,3),by rw [chain, edgeSet_fromEdgeSet]; exact ⟨by simp,by decide⟩⟩

example : ¬ ∃ M : chain.lineGraph.Subgraph, M.IsMatching ∧ M.verts = {left,right} := by
  rintro ⟨M,hm,used⟩
  obtain ⟨j,adj,_⟩ := hm (show left ∈ M.verts by simp [used])
  have hj := M.edge_vert (M.adj_symm adj); rw [used] at hj
  rcases Set.mem_insert_iff.mp hj with rfl | hj
  · exact (M.adj_sub adj).ne rfl
  · obtain rfl : j = right := hj
    obtain ⟨_,v,hl,hr⟩ := lineGraph_adj_iff_exists.mp (M.adj_sub adj)
    change v ∈ s((0 : Fin 4),1) at hl; change v ∈ s((2 : Fin 4),3) at hr
    simp only [Sym2.mem_iff] at hl hr; omega

end MathlibExt.Combinatorics.Matching.EdgePairingTests
