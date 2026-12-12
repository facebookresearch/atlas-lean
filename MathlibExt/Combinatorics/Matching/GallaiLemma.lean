/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.GallaiEdmonds
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Gallai's factor-criticality lemma

Two maximum matchings can exchange their edges on any one component of their union. Such a
component cannot contain three distinct exposed endpoints: connectedness needs at least one
fewer edge than vertices, while the two matchings together would have too few edges.
-/

public section

namespace MathlibExt.Combinatorics.Matching.GallaiEdmonds

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M N : G.Subgraph}

private theorem max_of_size {P : G.Subgraph} (hp : P.IsMatching)
    (he : P.edgeSet.ncard = matchingNum G) : IsMaximumMatching G P :=
  ⟨hp, fun _ h ↦ he ▸ ncard_le_matchingNum h⟩

private theorem not_adj_missed (hm : IsMaximumMatching G M) {x y : V} (hx : x ∉ M.verts)
    (hy : y ∉ M.verts) (he : G.Adj x y) : False := by
  let A := G.subgraphOfAdj he
  have ha := Subgraph.IsMatching.subgraphOfAdj he
  have hd : Disjoint M.support A.support := by
    rw [hm.1.support_eq_verts, ha.support_eq_verts, subgraphOfAdj_verts]
    exact Set.disjoint_left.mpr fun v hv hp ↦ (Set.mem_insert_iff.mp hp).elim
      (fun eq ↦ hx (eq ▸ hv)) (fun eq ↦ hy ((Set.mem_singleton_iff.mp eq) ▸ hv))
  have hp := hm.1.sup ha hd
  have hlt : M.verts ⊂ (M ⊔ A).verts := Set.ssubset_iff_of_subset Set.subset_union_left |>.mpr
    ⟨x, Set.mem_union_right _ (by change x ∈ ({x, y} : Set V); simp), hx⟩
  have hsize := Set.ncard_lt_ncard hlt
  rw [matching_verts_ncard_eq G hm.1, matching_verts_ncard_eq G hp] at hsize
  have := hm.le_ncard hp
  omega

private abbrev part (M : G.Subgraph) (s : Set V) := M.induce (M.verts ∩ s)

omit [Finite V] in
private theorem part_match (hm : M.IsMatching) {s : Set V}
    (hc : ∀ {x y}, M.Adj x y → x ∈ s → y ∈ s) : (part M s).IsMatching := by
  rintro x ⟨hx, hxs⟩
  obtain ⟨y, he, hy⟩ := hm hx
  exact ⟨y, ⟨⟨hx, hxs⟩, ⟨M.edge_vert he.symm, hc he hxs⟩, he⟩, fun z hz ↦ hy z hz.2.2⟩

private abbrev swapOn (M N : G.Subgraph) (s : Set V) := part M sᶜ ⊔ part N s

private theorem mix (hm : M.IsMatching) (hn : N.IsMatching) {s : Set V}
    (cm : ∀ {x y}, M.Adj x y → (x ∈ s ↔ y ∈ s))
    (cn : ∀ {x y}, N.Adj x y → (x ∈ s ↔ y ∈ s)) :
    (swapOn M N s).IsMatching ∧ (swapOn M N s).verts.ncard =
      (M.verts ∩ sᶜ).ncard + (N.verts ∩ s).ncard := by
  have h₁ : (part M sᶜ).IsMatching := part_match hm fun he ↦ (cm he).not.mp
  have h₂ : (part N s).IsMatching := part_match hn fun he ↦ (cn he).mp
  have hdis : Disjoint (part M sᶜ).verts (part N s).verts :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.2
  refine ⟨h₁.sup h₂ (h₁.support_eq_verts ▸ h₂.support_eq_verts ▸ hdis), ?_⟩
  exact Set.ncard_union_eq hdis

private theorem swap_max (hm : IsMaximumMatching G M) (hn : IsMaximumMatching G N) {s : Set V}
    (cm : ∀ {x y}, M.Adj x y → (x ∈ s ↔ y ∈ s))
    (cn : ∀ {x y}, N.Adj x y → (x ∈ s ↔ y ∈ s)) : IsMaximumMatching G (swapOn M N s) := by
  obtain ⟨hp, hp'⟩ := mix hm.1 hn.1 cm cn
  obtain ⟨hq, hq'⟩ := mix hn.1 hm.1 cn cm
  have split (t : Set V) : (t ∩ s).ncard + (t ∩ sᶜ).ncard = t.ncard := by
    have hd : Disjoint (t ∩ s) (t ∩ sᶜ) := Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2 ha.2)
    rw [← Set.ncard_union_eq hd, Set.inter_union_compl]
  have hM := split M.verts
  have hN := split N.verts
  rw [matching_verts_ncard_eq G hp] at hp'
  rw [matching_verts_ncard_eq G hq] at hq'
  rw [matching_verts_ncard_eq G hm.1, hm.ncard_eq_matchingNum] at hM
  rw [matching_verts_ncard_eq G hn.1, hn.ncard_eq_matchingNum] at hN
  have := ncard_le_matchingNum hp
  have := ncard_le_matchingNum hq
  exact max_of_size hp (by omega)

-- A matching restricted to one component of a larger graph, on the component's vertex type.
private def localPart {H : SimpleGraph V} (C : H.ConnectedComponent) (M : G.Subgraph)
    (hm : M.spanningCoe ≤ H) : C.toSimpleGraph.Subgraph where
  verts := {v | v.val ∈ M.verts}
  Adj x y := M.Adj x.val y.val
  adj_sub := fun e ↦ hm e
  edge_vert := fun e ↦ M.edge_vert e
  symm := ⟨fun _ _ e ↦ M.adj_symm e⟩

omit [Finite V] in
private theorem local_match {H : SimpleGraph V} (C : H.ConnectedComponent) (hm : M.spanningCoe ≤ H)
    (h : M.IsMatching) : (localPart C M hm).IsMatching := by
  intro x hx
  obtain ⟨y, he, hy⟩ := h hx
  exact ⟨⟨y, C.mem_supp_of_adj_mem_supp x.prop (hm he)⟩, he, fun z hz ↦ Subtype.ext (hy z.val hz)⟩

private theorem not_three (hm : M.IsMatching) (hn : N.IsMatching)
    (C : (M.spanningCoe ⊔ N.spanningCoe).ConnectedComponent) (x y z : C) (hxy : x ≠ y)
    (hx : x.val ∉ M.verts) (hy : y.val ∉ M.verts) (hz : z.val ∉ N.verts) : False := by
  let A := localPart C M le_sup_left
  let B := localPart C N le_sup_right
  have hA := matching_exposed_add C.toSimpleGraph (local_match C le_sup_left hm)
  have hB := matching_exposed_add C.toSimpleGraph (local_match C le_sup_right hn)
  change A.vertsᶜ.ncard + 2 * A.edgeSet.ncard = Nat.card C at hA
  change B.vertsᶜ.ncard + 2 * B.edgeSet.ncard = Nat.card C at hB
  have h₂ := (Set.one_lt_ncard_iff (s := A.vertsᶜ)).mpr ⟨x, y, hx, hy, hxy⟩
  have h₁ := (Set.ncard_pos (s := B.vertsᶜ)).mpr ⟨z, hz⟩
  have hcov : C.toSimpleGraph.edgeSet = A.edgeSet ∪ B.edgeSet := by ext ⟨u,v⟩; rfl
  have hc := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, hcov] at hc
  have := Set.ncard_union_le A.edgeSet B.edgeSet
  omega

/-- **Exchange of exposed vertices.** If one maximum matching misses two distinct vertices
$x,y$ and another misses $z$, a maximum matching misses $z$ and at least one of $x,y$.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorem 5, pp. 3–4](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3), for the
maximum-matching structure; the local exchange statement is proved by exchanging components. -/
theorem exchange_missed_vertices (hm : IsMaximumMatching G M) (hn : IsMaximumMatching G N)
    {x y z : V} (hx : x ∉ M.verts) (hy : y ∉ M.verts) (hxy : x ≠ y) (hz : z ∉ N.verts) :
    ∃ P : G.Subgraph, IsMaximumMatching G P ∧ z ∉ P.verts ∧ (x ∉ P.verts ∨ y ∉ P.verts) := by
  let H := M.spanningCoe ⊔ N.spanningCoe
  let C := H.connectedComponentMk z
  have hzc : z ∈ C.supp := rfl
  have alt : x ∉ C.supp ∨ y ∉ C.supp := by
    by_contra! h
    exact not_three hm.1 hn.1 C ⟨x, h.1⟩ ⟨y, h.2⟩ ⟨z, hzc⟩ (fun e ↦ hxy (congrArg Subtype.val e))
      hx hy hz
  refine ⟨swapOn M N C.supp, swap_max hm hn (fun e ↦ C.mem_supp_congr_adj (.inl e))
    (fun e ↦ C.mem_supp_congr_adj (.inr e)), ?_, ?_⟩
  · exact fun h ↦ h.elim (fun h ↦ h.2 hzc) (fun h ↦ hz h.1)
  · exact alt.imp (fun hc h ↦ h.elim (fun h ↦ hx h.1) (fun h ↦ hc h.2))
      (fun hc h ↦ h.elim (fun h ↦ hy h.1) (fun h ↦ hc h.2))

/-- **Exposed vertices in a connected region of $D$.** A maximum matching cannot miss two
distinct endpoints of a walk all of whose vertices can each be missed by a maximum matching.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorem 5(b), p. 3](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3), for the
near-perfect restriction to each $D$-component. -/
theorem not_missed_pair_on_walk {u v : V} (p : G.Walk u v) :
    (∀ w ∈ p.support, w ∈ gallaiD G) → ∀ M : G.Subgraph,
      IsMaximumMatching G M → u ∉ M.verts → v ∉ M.verts → u ≠ v → False := by
  induction p with
  | nil => exact fun _ _ _ _ _ h ↦ h rfl
  | @cons x y z he p ih =>
    intro hD M hm hx hz hxz
    by_cases hyz : y = z
    · exact not_adj_missed hm hx hz (hyz ▸ he)
    obtain ⟨N, hn, hy⟩ := hD y (List.mem_cons_of_mem _ p.start_mem_support)
    obtain ⟨P, hP, hyP, hxP | hzP⟩ := exchange_missed_vertices hm hn hx hz hxz hy
    · exact not_adj_missed hP hxP hyP he
    · exact ih (fun w hw ↦ hD w (List.mem_cons_of_mem _ hw)) P hP hyP hzP hyz

private theorem not_missed_pair (hD : ∀ v, v ∈ gallaiD G) {u v : V} (p : G.Walk u v) :
    ∀ (M : G.Subgraph), IsMaximumMatching G M → u ∉ M.verts → v ∉ M.verts → u ≠ v → False :=
  not_missed_pair_on_walk p (fun w _ ↦ hD w)

private theorem lift_deletion {v : V} {R : (G.induce {v}ᶜ).Subgraph}
    (hR : IsMaximumMatching _ R) (he : matchingNum (G.induce {v}ᶜ) = matchingNum G) :
    IsMaximumMatching G (R.map (Embedding.induce {v}ᶜ).toHom) ∧
      v ∉ (R.map (Embedding.induce {v}ᶜ).toHom).verts := by
  let e := Embedding.induce (G := G) {v}ᶜ
  refine ⟨max_of_size (hR.1.map e.toHom e.injective) ?_, ?_⟩
  · rw [Subgraph.edgeSet_map]
    change (Sym2.map Subtype.val '' R.edgeSet).ncard = matchingNum G
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      hR.ncard_eq_matchingNum, he]
  · rintro ⟨x, _, h⟩
    exact x.prop (Set.mem_singleton_iff.mpr h)

/-- **Gallai's factor-criticality lemma.** Let $G$ be a connected finite simple graph on $n$
vertices. If deleting any one vertex leaves its matching number unchanged, then $G$ is
factor-critical: every such deletion has a perfect matching. Moreover, $n$ is odd and
$\nu(G)=(n-1)/2$.

Source: A. Sebő, *Color-critical Graphs and Hereditary Hypergraphs*,
[§1, Gallai's lemma, pp. 1–2, and its application on p. 3](https://arxiv.org/pdf/1910.11302v1#page=1). -/
theorem factorCritical_of_matchingNum_delete_eq (G : SimpleGraph V) (hc : G.Connected)
    (hdel : ∀ v : V, matchingNum (G.induce {v}ᶜ) = matchingNum G) :
    IsFactorCritical G ∧ Odd (Nat.card V) ∧ matchingNum G = (Nat.card V - 1) / 2 := by
  have : Nonempty V := hc.nonempty
  have hD (v : V) : v ∈ gallaiD G := by
    obtain ⟨R, hR⟩ := exists_maximum_matching (G.induce {v}ᶜ)
    exact ⟨_, lift_deletion hR (hdel v)⟩
  have exposed {v : V} {M : G.Subgraph} (hm : IsMaximumMatching G M) (hv : v ∉ M.verts) :
      M.vertsᶜ = {v} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun he ↦ (Set.mem_singleton_iff.mp he) ▸ hv⟩
    exact Set.mem_singleton_iff.mpr (by_contra fun hn ↦
      not_missed_pair hD (hc x v).some M hm hx hv hn)
  have hfc : IsFactorCritical G := by
    intro v
    obtain ⟨R, hR⟩ := exists_maximum_matching (G.induce {v}ᶜ)
    obtain ⟨hm, hv⟩ := lift_deletion hR (hdel v)
    refine ⟨R, hR.1, fun x ↦ ?_⟩
    by_contra hmiss
    have hx : x.val ∈ (R.map (Embedding.induce {v}ᶜ).toHom).vertsᶜ := by
      rintro ⟨w, hw, he⟩
      exact hmiss (Subtype.ext he ▸ hw)
    rw [exposed hm hv] at hx
    exact x.prop hx
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨M, hm, hv⟩ := hD v
  have h := matching_exposed_add G hm.1
  rw [exposed hm hv, Set.ncard_singleton, hm.ncard_eq_matchingNum] at h
  exact ⟨hfc, hfc.odd_card, by omega⟩

end MathlibExt.Combinatorics.Matching.GallaiEdmonds
