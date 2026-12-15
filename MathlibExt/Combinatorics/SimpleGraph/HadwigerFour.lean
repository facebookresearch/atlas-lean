/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Cycle
import Mathlib.Tactic.FinCases

/-!
# The case k = 4 of Hadwiger's conjecture

A connected vertex set with three neighbours on a disjoint cycle gives a complete minor of
order four. We find this configuration in a graph of minimum degree three by taking a maximal
connected set whose removal leaves a cycle.
-/

public section

namespace MetaMathlibExt

open SimpleGraph List

variable {V : Type} {G : SimpleGraph V}

private abbrev KFour (G : SimpleGraph V) [Finite V] := IsMinor (cliqueFinGraph 4) ⟨V, G⟩
private abbrev verts (l : List V) : Set V := {x | x ∈ l}
private def Linked (G : SimpleGraph V) (A B : Set V) : Prop := ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
private theorem linked_symm {A B : Set V} (h : Linked G A B) : Linked G B A := by
  obtain ⟨a, ha, b, hb, he⟩ := h
  exact ⟨b, hb, a, ha, he.symm⟩

private theorem four_sets [Finite V] {A B C D : Set V}
    (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (cc : (G.induce C).Connected) (cd : (G.induce D).Connected)
    (dab : Disjoint A B) (dac : Disjoint A C) (dad : Disjoint A D)
    (dbc : Disjoint B C) (dbd : Disjoint B D) (dcd : Disjoint C D)
    (ab : Linked G A B) (ac : Linked G A C) (ad : Linked G A D)
    (bc : Linked G B C) (bd : Linked G B D) (cd' : Linked G C D) : KFour G := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  let branch (i : Fin 4) := match i.val with | 0 => A | 1 => B | 2 => C | _ => D
  refine ⟨branch, ⟨?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | assumption | apply Disjoint.symm; assumption
  · intro i j hij
    have hne := cliqueFinGraph_adj.mp hij
    change Linked G _ _
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply linked_symm; assumption

private def RingList (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧ Cycle.Chain G.Adj l

private theorem list_connected {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) :
    (G.induce (verts l)).Connected := by
  exact (congrArg (fun t ↦ (G.induce (verts t)).Connected) (Walk.support_ofSupport hl hc)).mp
    (Walk.ofSupport l hl hc).connected_induce_support

private theorem linked_of_join {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (h : (p ++ q).IsChain G.Adj) : Linked G (verts p) (verts q) :=
  ⟨_, p.getLast_mem hp, _, q.head_mem hq, h.rel_getLast_head_of_append hp hq⟩

private theorem four_of_three_contacts [Finite V] {S : Set V} {l : List V}
    (hc : (G.induce S).Connected) (hl : RingList G l) (hdis : Disjoint S (verts l))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ l) (hb : b ∈ l) (hc' : c ∈ l)
    (hA : ∃ s ∈ S, G.Adj s a) (hB : ∃ s ∈ S, G.Adj s b) (hC : ∃ s ∈ S, G.Adj s c) : KFour G := by
  classical
  let mark (v : V) : Bool := decide (∃ s ∈ S, G.Adj s v)
  let M := l.filter mark
  have hm (v) (hv : v ∈ l) (he : ∃ s ∈ S, G.Adj s v) : v ∈ M := by simp [M, mark, hv, he]
  have ma := hm a ha hA
  have mb := hm b hb hB
  have mc := hm c hc' hC
  obtain ⟨x, y, z, rest, heq⟩ : ∃ x y z rest, M = x :: y :: z :: rest := by
    cases h : M with
    | nil => simp [h] at ma
    | cons x t =>
      cases t with
      | nil => simp [h] at ma mb; exact (hab (ma.trans mb.symm)).elim
      | cons y t =>
        cases t with
        | nil => simp [h] at ma mb mc; grind only
        | cons z t => exact ⟨_, _, _, _, rfl⟩
  have hits {v} (hv : v ∈ M) : ∃ s ∈ S, G.Adj s v := by simpa [mark] using (List.mem_filter.mp hv).2
  have hxyz : (x :: y :: z :: rest).Sublist l := heq ▸ (show M.Sublist l from List.filter_sublist)
  obtain ⟨P, R, hPR, hx, hrest⟩ := List.cons_sublist_iff.mp hxyz
  obtain ⟨Q, U, hQU, hy, hlast⟩ := List.cons_sublist_iff.mp hrest
  have hz : z ∈ U := hlast.subset List.mem_cons_self
  have hp := List.ne_nil_of_mem hx
  have hq := List.ne_nil_of_mem hy
  have hu := List.ne_nil_of_mem hz
  have hlst : l = P ++ Q ++ U := by rw [hPR, hQU, List.append_assoc]
  have hn := hl.1
  rw [hlst, List.nodup_append, List.nodup_append] at hn
  have sep {p q : List V} (h : ∀ v ∈ p, ∀ w ∈ q, v ≠ w) : Disjoint (verts p) (verts q) :=
    Set.disjoint_left.mpr fun _ hv hw ↦ h _ hv _ hw rfl
  have out {p : List V} (h : ∀ v ∈ p, v ∈ l) : Disjoint S (verts p) := hdis.mono_right (fun _ ↦ h _)
  have hne := List.ne_nil_of_mem ha
  have chain := (Cycle.chain_ne_nil G.Adj hne).mp hl.2.2
  have hclose : G.Adj (l.getLast hne) (l.head hne) :=
    (List.isChain_cons.mp chain).1 _ (List.head?_eq_some_head hne)
  have chain' := (List.isChain_cons.mp chain).2
  rw [hlst] at chain'
  simp only [hlst] at hclose
  have hlink {v : V} {p : List V} (hv : v ∈ M) (hvp : v ∈ p) : Linked G S (verts p) := by
    obtain ⟨s, hs, he⟩ := hits hv
    exact ⟨s, hs, v, hvp, he⟩
  refine four_sets hc (list_connected hp chain'.left_of_append.left_of_append)
    (list_connected hq chain'.left_of_append.right_of_append)
    (list_connected hu chain'.right_of_append)
    (out (by simp [hlst]; tauto)) (out (by simp [hlst]; tauto)) (out (by simp [hlst]; tauto))
    (sep hn.1.2.2) (sep (fun v hv ↦ hn.2.2 v (List.mem_append_left _ hv)))
    (sep (fun v hv ↦ hn.2.2 v (List.mem_append_right _ hv)))
    (hlink (by simp [heq]) hx) (hlink (by simp [heq]) hy) (hlink (by simp [heq]) hz)
    (linked_of_join hp hq chain'.left_of_append) ?_ ?_
  · refine linked_symm ⟨_, U.getLast_mem hu, _, P.head_mem hp, ?_⟩
    simpa only [List.getLast_append_of_ne_nil _ hu, List.head_append_of_ne_nil hp,
      List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hp Q)] using hclose
  · apply linked_of_join hq hu
    rw [List.append_assoc] at chain'
    exact chain'.right_of_append

private theorem two_small_degrees [Fintype V] [Nontrivial V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hf : F.IsAcyclic) : ∃ x y, x ≠ y ∧ F.degree x ≤ 1 ∧ F.degree y ≤ 1 := by
  classical
  obtain ⟨T, hle, _, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hf
  obtain ⟨x, y, hxy, hx, hy⟩ := hT.exists_ne_and_degree_eq_one
  exact ⟨x, y, hxy, (degree_le_of_le hle).trans_eq hx, (degree_le_of_le hle).trans_eq hy⟩

private theorem ring_outside_of_cycle {U : Set V} {a : U} {c : (G.induce U).Walk a a}
    (hc : c.IsCycle) : ∃ l, RingList G l ∧ ∀ v ∈ l, v ∈ U := by
  let p := c.map (Embedding.induce U).toHom
  have hp : p.IsCycle := hc.map Subtype.val_injective
  refine ⟨p.tail.support, ⟨hp.isPath_tail.support_nodup, ?_, ?_⟩, ?_⟩
  · rw [Walk.length_support, Walk.length_tail]; have := hp.three_le_length; omega
  · rw [Cycle.chain_ne_nil _ p.tail.support_ne_nil, p.tail.getLast_support]
    exact Walk.cons_support_tail hp.not_nil ▸ p.isChain_adj_support
  · intro v hv
    have hmem : v ∈ p.support := Walk.cons_support_tail hp.not_nil ▸ List.mem_cons_of_mem _ hv
    rw [show p = c.map (Embedding.induce U).toHom from rfl, Walk.support_map] at hmem
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hmem
    exact z.property

-- A leaf after deleting S and a must have had a neighbour in S: it has lost at most one
-- neighbour to a and still has at most one in the remaining graph.
private theorem leaf_touches [Fintype V] [DecidableRel G.Adj] {S : Set V} {a : V}
    (hd : ∀ x, 3 ≤ G.degree x) (x : ↥((insert a S : Set V)ᶜ))
    [DecidableRel (G.induce (insert a S)ᶜ).Adj] [Fintype ↥((insert a S : Set V)ᶜ)]
    (hx : (G.induce (insert a S)ᶜ).degree x ≤ 1) : ∃ s ∈ S, G.Adj s x := by
  classical
  by_contra! h
  let U : Set V := (insert a S)ᶜ
  let B := ((G.induce U).neighborFinset x).image Subtype.val
  have hB : B.card ≤ 1 := by
    calc
      B.card ≤ _ := Finset.card_image_le
      _ = _ := card_neighborFinset_eq_degree _ _
      _ ≤ 1 := hx
  have hsub : G.neighborFinset x ⊆ insert a B := by
    intro y hy
    have hxy := (G.mem_neighborFinset _ _).mp hy
    obtain rfl | hya := eq_or_ne y a
    · exact Finset.mem_insert_self ..
    have hyS : y ∉ S := fun hs ↦ h y hs hxy.symm
    let y' : U := ⟨y, by simp [U, hya, hyS]⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨y', ((G.induce U).mem_neighborFinset _ _).mpr hxy, rfl⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le a B)
  rw [card_neighborFinset_eq_degree] at hle
  have := hd x
  omega

private theorem kFour_of_connected [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hd : ∀ v, 3 ≤ G.degree v) : KFour G := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hcard := (hd v).trans_lt (G.degree_lt_card_verts v)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcyc : ¬G.IsAcyclic := by
    intro h
    obtain ⟨x, _, _, hx, _⟩ := two_small_degrees G h
    have := hd x
    omega
  let good (S : Set V) := (S = ∅ ∨ (G.induce S).Connected) ∧
    ∃ l : List V, RingList G l ∧ Disjoint S (verts l)
  have hseed : good ∅ := by
    obtain ⟨a, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
    have h0 := hc.three_le_length
    exact ⟨.inl rfl, c.tail.support, ⟨hc.isPath_tail.support_nodup,
      by rw [Walk.length_support, Walk.length_tail]; omega,
      by rw [Cycle.chain_ne_nil _ c.tail.support_ne_nil, c.tail.getLast_support];
         exact Walk.cons_support_tail hc.not_nil ▸ c.isChain_adj_support⟩, by simp⟩
  obtain ⟨S, hS⟩ := Set.toFinite {S | good S} |>.exists_maximal ⟨∅, hseed⟩
  change Maximal good S at hS
  obtain ⟨hconnS, l, hl, hdis⟩ := hS.1
  let canAdd (z : V) := S = ∅ ∨ ∃ s ∈ S, G.Adj s z
  have grow (z : V) (hz : canAdd z) : (G.induce (insert z S)).Connected := by
    have single (he : S = ∅) : (G.induce (insert z S)).Connected := by
      have eqn : insert z S = {z} := by ext; simp [he]
      exact (congrArg (fun T ↦ (G.induce T).Connected) eqn).mpr Connected.of_subsingleton
    rcases hconnS with h | h
    · exact single h
    rcases hz with he | ⟨s, hs, hsz⟩
    · exact single he
    have h1 : (G.induce {z}).Connected := Connected.of_subsingleton
    exact Set.singleton_union ▸
      connected_induce_union h1.preconnected h.preconnected rfl hs hsz.symm
  have no_cycle (z : V) (hz : canAdd z) (hn : z ∉ S) {p : List V} (hp : RingList G p)
      (havoid : Disjoint (insert z S) (verts p)) : False :=
    hn ((hS.le_of_ge ⟨.inr (grow z hz), p, hp, havoid⟩ (Set.subset_insert ..)) (Set.mem_insert ..))
  have on_cycle (z : V) (hz : canAdd z) (hn : z ∉ S) : z ∈ l := by
    by_contra h
    apply no_cycle z hz hn hl
    exact Set.disjoint_left.mpr fun w hw hwl ↦ (Set.mem_insert_iff.mp hw).elim
      (fun he ↦ h (he ▸ hwl)) (fun hs ↦ Set.disjoint_left.mp hdis hs hwl)
  have hlen := hl.2.1
  have hne : l ≠ [] := by intro he; simp [he] at hlen
  obtain ⟨a, ha, hcan⟩ : ∃ a ∉ S, canAdd a := by
    let z := l.head hne
    have hz : z ∉ S := fun hs ↦ Set.disjoint_left.mp hdis hs (l.head_mem hne)
    rcases S.eq_empty_or_nonempty with he | ⟨s, hs⟩
    · exact ⟨z, hz, .inl he⟩
    obtain ⟨w⟩ := hconn s z
    obtain ⟨d, _, h₁, h₂⟩ := w.exists_boundary_dart S hs hz
    exact ⟨_, h₂, .inr ⟨_, h₁, d.adj⟩⟩
  let U : Set V := (insert a S)ᶜ
  have hforest : (G.induce U).IsAcyclic := by
    by_contra hn
    obtain ⟨_, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hn
    obtain ⟨q, hq, hall⟩ := ring_outside_of_cycle hc
    exact no_cycle a hcan ha hq (Set.disjoint_left.mpr fun x hx hqx ↦ hall x hqx hx)
  have hsub : l.toFinset ⊆ insert a U.toFinset := by
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    have hxs : x ∉ S := fun hs ↦ Set.disjoint_left.mp hdis hs (List.mem_toFinset.mp hx)
    exact Finset.mem_insert_of_mem (Set.mem_toFinset.mpr (by simp [U, hxa, hxs]))
  have hn := (Finset.card_le_card hsub).trans (Finset.card_insert_le a U.toFinset)
  rw [List.toFinset_card_of_nodup hl.1, Set.toFinset_card] at hn
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy, hx, hy⟩ := two_small_degrees (G.induce U) hforest
  have hxT := leaf_touches hd x hx
  have hyT := leaf_touches hd y hy
  have hSne : S ≠ ∅ := fun he ↦ by simpa [he] using (Set.nonempty_of_mem hxT.choose_spec.1)
  have hcs := hconnS.resolve_left hSne
  have haT := hcan.resolve_left hSne
  have hxp : (x : V) ≠ a ∧ (x : V) ∉ S :=
    ⟨fun he ↦ x.property (Set.mem_insert_iff.mpr (.inl he)), fun hs ↦ x.property (.inr hs)⟩
  have hyp : (y : V) ≠ a ∧ (y : V) ∉ S :=
    ⟨fun he ↦ y.property (Set.mem_insert_iff.mpr (.inl he)), fun hs ↦ y.property (.inr hs)⟩
  exact four_of_three_contacts hcs hl hdis hxp.1.symm hyp.1.symm (Subtype.coe_ne_coe.mpr hxy)
    (on_cycle _ hcan ha) (on_cycle _ (.inr hxT) hxp.2) (on_cycle _ (.inr hyT) hyp.2) haT hxT hyT

-- A branch-set model in an induced subgraph is also a model in the ambient graph.
private theorem kFour_of_induce [Finite V] (S : Set V) (h : KFour (G.induce S)) : KFour G := by
  obtain ⟨B, hB⟩ := (isMinor_iff_exists_branchSetModel _ _).mp h
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨fun i ↦ Subtype.val '' B i, ⟨?_, ?_, ?_⟩⟩
  · intro i
    let f : ((G.induce S).induce (B i)) →g G.induce (Subtype.val '' B i) :=
      ⟨Set.imageFactorization Subtype.val _, fun e ↦ e⟩
    exact (hB.connected i).map f Set.imageFactorization_surjective
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp (hB.disjoint hij) hx (Subtype.ext he ▸ hy)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.edge hij
    exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, hxy⟩

private theorem kFour_of_degree [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hd : ∀ v, 3 ≤ G.degree v) : KFour G := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk v
  apply kFour_of_induce C.supp
  apply kFour_of_connected (G := G.induce C.supp) C.connected_toSimpleGraph
  intro w
  exact (hd w).trans_eq (degree_induce_of_neighborSet_subset (s := C.supp) (v := w)
    (fun x hx ↦ C.mem_supp_of_adj_mem_supp w.property hx)).symm

/-- **Three-colourability without a complete minor of order four.** A finite simple graph
$G$ that has no $K_4$ minor admits a proper colouring with three colours.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §7.3, Corollary 7.3.3, p. 190
([Chapter 7](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch7.pdf#page=12)). -/
theorem colorable_three_of_not_isMinor_cliqueFinGraph_four {V : Type} [Finite V] (G : SimpleGraph V)
    (hminor : ¬IsMinor (cliqueFinGraph 4) ⟨V, G⟩) : G.Colorable 3 := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : G.IsDegenerate 2 := by
    intro W hW _
    by_contra! h
    have : Nonempty W := hW.to_subtype
    apply hminor (kFour_of_induce W (kFour_of_degree ?_))
    intro v
    have heq := congrArg Finset.card (G.map_neighborFinset_induce (s := W) v)
    rw [Finset.card_map, card_neighborFinset_eq_degree] at heq
    rw [heq]
    have hcard : (G.neighborFinset v ∩ W.toFinset).card = (G.neighborSet v ∩ W).ncard := by
      rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card]
      congr 1
      ext x
      simp
    rw [hcard]
    exact h v v.property
  exact hdeg.colorable

/-- **Complete minor of order four from chromatic number at least four.** A finite simple
graph $G$ contains the complete graph $K_4$ as a minor whenever $\chi(G)\ge 4$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §7.3, Corollary 7.3.3, p. 190
([Chapter 7](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch7.pdf#page=12)). -/
theorem isMinor_cliqueFinGraph_four_of_chromaticNumber {V : Type} [Finite V] (G : SimpleGraph V)
    (hχ : 4 ≤ G.chromaticNumber) : IsMinor (cliqueFinGraph 4) ⟨V, G⟩ := by
  by_contra hminor
  have hc := colorable_three_of_not_isMinor_cliqueFinGraph_four G hminor
  exact (by decide : ¬(4 : ℕ∞) ≤ 3) (hχ.trans (chromaticNumber_le_iff_colorable.mpr hc))

end MetaMathlibExt
