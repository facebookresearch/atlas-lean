/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
import MathlibExt.Combinatorics.SimpleGraph.Clique
import MathlibExt.Combinatorics.SimpleGraph.LongestCycle
import Mathlib.Data.List.Cycle

/-!
# Connectivity, independence number, and Hamilton cycles

On a longest cycle, the successors of the neighbours of an outside component form an independent
set. Adding a vertex of the component makes this set larger than the separating neighbourhood.
-/

public section

namespace SimpleGraph

open List

variable {V : Type*} {G : SimpleGraph V}

private theorem chain_append_of_adj {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (h₁ : p.IsChain G.Adj) (h₂ : q.IsChain G.Adj) (he : G.Adj (p.getLast hp) (q.head hq)) :
    (p ++ q).IsChain G.Adj := by
  apply h₁.append h₂
  simpa [p.getLast?_eq_some_getLast hp, q.head?_eq_some_head hq] using he

private theorem chain_and_closing_edge {l : List V} (hn : l ≠ []) :
    Cycle.Chain G.Adj (l : Cycle V) ↔ l.IsChain G.Adj ∧ G.Adj (l.getLast hn) (l.head hn) := by
  rw [Cycle.chain_ne_nil _ hn, List.isChain_cons, List.head?_eq_some_head hn]
  simp [and_comm]

private theorem cycle_of_listing {l : List V} (hd : l.Nodup) (hc : Cycle.Chain G.Adj l)
    (hlen : 3 ≤ l.length) : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  have hn : l ≠ [] := fun he ↦ by simp [he] at hlen
  obtain ⟨h, hclose⟩ := (chain_and_closing_edge hn).mp hc
  let p := Walk.ofSupport l hn h
  have hp : p.IsPath := by simpa [p, Walk.isPath_def] using hd
  let c := p.concat hclose
  have heq : c.length = l.length := by simp [c, p, Walk.length_ofSupport]; omega
  refine ⟨_, c, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, heq ▸ hlen⟩, heq⟩
  simpa [c, Walk.dropLast_concat] using hp

-- Cut just after x, so that x becomes the last vertex and its successor the first.
private theorem rotate_end {l : List V} {x : V} (hx : x ∈ l) : ∃ t, l ~r (t ++ [x]) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  exact ⟨v ++ u, by simpa [List.append_assoc] using
    (List.isRotated_append (l := u ++ [x]) (l' := v))⟩

private theorem head_of_cut [DecidableEq V] {l p : List V} (h : l ~r p) (hd : l.Nodup)
    (hp : p ≠ []) {x : V} (hx : x ∈ l) (hend : p.getLast hp = x) :
    l.next x hx = p.head hp := by
  subst x
  exact (List.isRotated_next_eq h hd hx).trans (p.next_getLast_eq_head hp (h.perm.nodup_iff.mp hd))

-- No path listing exactly the cycle vertices can have both ends on the outside component:
-- a return path through that component would give a longer cycle.
private def NoEndPair (G : SimpleGraph V) (l : List V) (T : Finset V) : Prop :=
  ∀ (p : List V) (hp : p ≠ []), p.Perm l → p.IsChain G.Adj →
    p.head hp ∈ T → p.getLast hp ∈ T → False

private theorem successor_not_mem [DecidableEq V] {l : List V} {T : Finset V} (hd : l.Nodup)
    (hc : Cycle.Chain G.Adj l) (hstop : NoEndPair G l T) {x : V} (hx : x ∈ l) (hxT : x ∈ T) :
    l.next x hx ∉ T := by
  obtain ⟨t, hr⟩ := rotate_end hx
  have hn : t ++ [x] ≠ [] := by simp
  have hnxt := head_of_cut hr hd hn hx (List.getLast_append_singleton t)
  have hchain := (chain_and_closing_edge hn).mp (Cycle.coe_eq_coe.mpr hr ▸ hc)
  exact fun h ↦ hstop _ hn hr.perm.symm hchain.1 (hnxt ▸ h) (by simpa using hxT)

-- Cutting after x and y gives two arcs. If their first vertices are adjacent, reversing the
-- first arc and joining it to the second gives a spanning path from y to x.
private theorem successors_not_adj [DecidableEq V] {l : List V} {T : Finset V} (hd : l.Nodup)
    (hc : Cycle.Chain G.Adj l) (hstop : NoEndPair G l T) {x y : V} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) (hxT : x ∈ T) (hyT : y ∈ T) : ¬G.Adj (l.next x hx) (l.next y hy) := by
  obtain ⟨t, hr⟩ := rotate_end hx
  have hyt : y ∈ t := by simpa [hxy.symm] using hr.mem_iff.mp hy
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hyt
  let P := s ++ [y]
  let Q := u ++ [x]
  have hp : P ≠ [] := by simp [P]
  have hq : Q ≠ [] := by simp [Q]
  have hrot : l ~r (P ++ Q) := by simpa [P, Q, List.append_assoc] using hr
  have hrot' := hrot.trans List.isRotated_append
  have hnxt := head_of_cut hrot hd (List.append_ne_nil_of_left_ne_nil hp _) hx
    (by rw [List.getLast_append_of_ne_nil _ hq]; exact List.getLast_append_singleton _)
  have hnxt' := head_of_cut hrot' hd (List.append_ne_nil_of_left_ne_nil hq _) hy
    (by rw [List.getLast_append_of_ne_nil _ hp]; exact List.getLast_append_singleton _)
  rw [List.head_append_of_ne_nil hp] at hnxt
  rw [List.head_append_of_ne_nil hq] at hnxt'
  intro ha
  have hc' := ((chain_and_closing_edge (List.append_ne_nil_of_left_ne_nil hp Q)).mp
    (Cycle.coe_eq_coe.mpr hrot ▸ hc)).1
  have hpr : P.reverse ≠ [] := by simpa using hp
  have hpath : (P.reverse ++ Q).IsChain G.Adj := by
    refine chain_append_of_adj hpr hq (List.isChain_reverse.mpr ?_) hc'.right_of_append ?_
    · exact hc'.left_of_append.imp fun {_ _} h ↦ h.symm
    · simpa [List.getLast_reverse, ← hnxt, ← hnxt'] using ha
  apply hstop _ (List.append_ne_nil_of_left_ne_nil hpr Q)
    ((P.reverse_perm.append (List.Perm.refl Q)).trans hrot.perm.symm) hpath
  · simpa [List.head_append_of_ne_nil hpr, List.head_reverse, P] using hyT
  · simpa [List.getLast_append_of_ne_nil _ hq, Q] using hxT

private abbrev Exterior (l : List V) := {z : V | z ∉ l}

-- The component is specified by one outside vertex, rather than by a choice of representatives.
private def Attaches (G : SimpleGraph V) (l : List V) (o : Exterior l) (x : V) : Prop :=
  ∃ d : Exterior l, (G.induce (Exterior l)).Reachable o d ∧ G.Adj x d

private theorem no_end_pair_of_longest {l : List V} (o : Exterior l) {T : Finset V}
    (hT : ∀ z, z ∈ T ↔ z ∈ l ∧ Attaches G l o z) (hd : l.Nodup) (h₃ : 3 ≤ l.length)
    (hmax : ∀ t : List V, t.Nodup → Cycle.Chain G.Adj t → 3 ≤ t.length → t.length ≤ l.length) :
    NoEndPair G l T := by
  intro p hp hperm hpath hfirst hlast
  obtain ⟨x, hx, hex⟩ := ((hT _).mp hlast).2
  obtain ⟨y, hy, hey⟩ := ((hT _).mp hfirst).2
  obtain ⟨q, hq⟩ := (hx.symm.trans hy).exists_isPath
  let r := q.map (Embedding.induce (Exterior l)).toHom
  have hr : r.IsPath := hq.map Subtype.val_injective
  have hr₁ : r.support.head r.support_ne_nil = (x : V) := r.head_support
  have hr₂ : r.support.getLast r.support_ne_nil = (y : V) := r.getLast_support
  have hdisj : ∀ a ∈ p, ∀ b ∈ r.support, a ≠ b := by
    rintro a ha b hb rfl
    rw [show r = q.map (Embedding.induce (Exterior l)).toHom from rfl, Walk.support_map] at hb
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
    exact z.property (hperm.mem_iff.mp ha)
  have hnd := List.nodup_append.mpr ⟨hperm.nodup_iff.mpr hd, hr.support_nodup, hdisj⟩
  have hne := List.append_ne_nil_of_left_ne_nil hp r.support
  have hchain : Cycle.Chain G.Adj (p ++ r.support) := by
    apply (chain_and_closing_edge hne).mpr
    constructor
    · exact chain_append_of_adj hp r.support_ne_nil hpath r.isChain_adj_support (hr₁ ▸ hex)
    · rw [List.getLast_append_of_ne_nil _ r.support_ne_nil, List.head_append_of_ne_nil hp, hr₂]
      exact hey.symm
  have hlen := hperm.length_eq
  have hpos := List.length_pos_iff.mpr r.support_ne_nil
  have := hmax _ hnd hchain (by rw [List.length_append]; omega)
  rw [List.length_append] at this
  omega

private theorem attachment_card_ge [Fintype V] {l : List V} (o : Exterior l) {T : Finset V}
    (hT : ∀ z, z ∈ T ↔ z ∈ l ∧ Attaches G l o z) {z : V} (hz : z ∈ l) (hzT : z ∉ T)
    (hconn : G.IsVertexConnected G.indepNum) : G.indepNum ≤ T.card := by
  classical
  by_contra! hlt
  let S := (↑T : Set V)ᶜ
  have ho : (o : V) ∈ S := fun h ↦ o.property ((hT _).mp h).1
  obtain ⟨p⟩ := hconn.connected_induce_compl T hlt ⟨o, ho⟩ ⟨z, hzT⟩
  let R : Set S := {v | ∃ hv : (v : V) ∉ l, (G.induce (Exterior l)).Reachable o ⟨v, hv⟩}
  have hoR : (⟨o, ho⟩ : S) ∈ R := ⟨o.property, .rfl⟩
  have hzR : (⟨z, hzT⟩ : S) ∉ R := fun ⟨hn, _⟩ ↦ hn hz
  obtain ⟨d, _, ⟨hu, hreach⟩, hnot⟩ := p.exists_boundary_dart R hoR hzR
  let u := d.toProd.1
  let v := d.toProd.2
  have huv : G.Adj (u : V) (v : V) := d.adj
  by_cases hv : (v : V) ∈ l
  · exact v.property ((hT _).mpr ⟨hv, ⟨⟨u, hu⟩, hreach, huv.symm⟩⟩)
  · have hstep : (G.induce (Exterior l)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact hnot ⟨hv, hreach.trans hstep.reachable⟩

/-- **Chvátal–Erdős Hamiltonicity criterion.** Every finite simple graph $G$ with at least three
vertices and vertex connectivity at least its independence number has a Hamilton cycle.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 10.1.2, p. 325
([Chapter 10](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch10.pdf)). -/
theorem isHamiltonian_of_isVertexConnected_indepNum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hconn : G.IsVertexConnected G.indepNum) : G.IsHamiltonian := by
  classical
  obtain rfl | htop := eq_or_ne G ⊤
  · exact isHamiltonian_top hn
  obtain ⟨a, b, hab, hnon⟩ := ne_top_iff_exists_not_adj.mp htop
  have h₂ := two_le_indepNum_of_nonedge hab hnon
  have hbi : G.IsVertexConnected 2 :=
    ⟨by omega, fun s hs ↦ hconn.connected_induce_compl s (hs.trans_le h₂)⟩
  obtain ⟨c₀, hc₀⟩ := hbi.exists_cycle_through a
  obtain ⟨w, c, hc, hlong⟩ := Walk.exists_isLongestCycle c₀ hc₀
  by_contra hnHam
  have hmiss : ∃ v, v ∉ c.support := by
    by_contra! hall
    exact hnHam ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hc, hall⟩).isHamiltonian)
  obtain ⟨v, hv⟩ := hmiss
  let l := c.tail.support
  have hd : l.Nodup := hc.isPath_tail.support_nodup
  have hne : l ≠ [] := c.tail.support_ne_nil
  have hlen : l.length = c.length := by
    rw [show l = c.tail.support from rfl, Walk.length_support, Walk.length_tail]
    have := hc.three_le_length
    omega
  have h₃ := hlen.symm ▸ hc.three_le_length
  have hchain : Cycle.Chain G.Adj l := by
    rw [Cycle.chain_ne_nil _ hne, show l.getLast hne = w from c.tail.getLast_support]
    exact Walk.cons_support_tail hc.not_nil ▸ c.isChain_adj_support
  let o : Exterior l :=
    ⟨v, fun hm ↦ hv (Walk.cons_support_tail hc.not_nil ▸ List.mem_cons_of_mem w hm)⟩
  let T := l.toFinset.filter (Attaches G l o)
  have hT (x) : x ∈ T ↔ x ∈ l ∧ Attaches G l o x := by simp [T]
  have hstop := no_end_pair_of_longest o hT hd h₃ (fun t hnd ht ht₃ ↦ by
    obtain ⟨z, q, hq, heq⟩ := cycle_of_listing hnd ht ht₃
    exact heq ▸ hlen.symm ▸ hlong z q hq)
  have hz : ∃ z ∈ l, z ∉ T := by
    by_contra! hall
    exact hstop l hne (.refl l) ((chain_and_closing_edge hne).mp hchain).1
      (hall _ (l.head_mem hne)) (hall _ (l.getLast_mem hne))
  obtain ⟨z, hzl, hzT⟩ := hz
  have hcut := attachment_card_ge o hT hzl hzT hconn
  let f (x : V) := if hx : x ∈ l then l.next x hx else x
  have hf {x} (hx : x ∈ T) : f x = l.next x ((hT x).mp hx).1 := dite_eq_left _
  have hm {x} (hx : x ∈ T) : f x ∈ l := hf hx ▸ l.next_mem _ _
  have hnT {x} (hx : x ∈ T) : f x ∉ T := hf hx ▸ successor_not_mem hd hchain hstop _ hx
  have hvo {x} (hx : x ∈ T) : ¬G.Adj (f x) v := fun h ↦
    hnT hx ((hT _).mpr ⟨hm hx, ⟨o, .rfl, h⟩⟩)
  have hinj : Set.InjOn f T := by
    intro x hx y hy heq
    rw [hf hx, hf hy] at heq
    have ex := l.prev_next hd x ((hT _).mp hx).1
    have ey := l.prev_next hd y ((hT _).mp hy).1
    grind
  have hind : G.IsIndepSet (↑(insert v (T.image f)) : Set V) := by
    rw [isIndepSet_iff]
    intro x hx y hy hxy h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨s, hs, rfl⟩ <;> rcases hy with rfl | ⟨t, ht, rfl⟩
    · exact hxy rfl
    · exact hvo ht h.symm
    · exact hvo hs h
    · exact successors_not_adj hd hchain hstop _ _ (fun he ↦ hxy (congrArg f he)) hs ht
        (hf hs ▸ hf ht ▸ h)
  have hnov : v ∉ T.image f := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact o.property (show v ∈ l from he ▸ hm hx)
  have hα := hind.card_le_indepNum
  rw [Finset.card_insert_of_notMem hnov, Finset.card_image_of_injOn hinj] at hα
  omega

end SimpleGraph
