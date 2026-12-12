/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import Mathlib.Data.ENat.Lattice

import MathlibExt.Combinatorics.Matching.GallaiEdmonds

/-!
# Gallai's matching and edge-cover identity

A matching packs edges without shared endpoints; an edge cover allows shared endpoints but
must meet every vertex. The two optimization problems are complementary in finite simple
graphs with no isolated vertices. Without this last hypothesis there need not be any cover.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **An edge cover by a finite set of edges.** Every member of the set must be an edge of
the given graph, and every vertex must be an endpoint of at least one member. The empty
set therefore covers a graph with no vertices, but cannot cover an isolated vertex.

Source: Xu, Fan and Tan, [Introduction, p. 2](https://arxiv.org/pdf/1401.2227v1#page=2),
for edge covers in a simple graph without isolated vertices. -/
def IsEdgeCover (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, e ∈ G.edgeSet) ∧ ∀ v : V, ∃ e ∈ F, v ∈ e

/-- **The minimum size of a finite edge cover.** Take the infimum of the sizes of the
edge covers in the extended natural numbers. An empty collection of covers gives infinity,
not size zero. A finite graph with no isolated vertices attains a finite minimum.

Source: Xu, Fan and Tan, [Introduction, p. 2](https://arxiv.org/pdf/1401.2227v1#page=2),
for the minimum cardinality on graphs admitting a cover. The infinity convention is used here. -/
noncomputable def edgeCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ F : {F : Finset (Sym2 V) // IsEdgeCover G F}, (F.val.card : ℕ∞)

private theorem cover_has_neighbor {F : Finset (Sym2 V)} (hF : IsEdgeCover G F) (v : V) :
    ∃ w, G.Adj v w := by
  obtain ⟨e, he, hv⟩ := hF.2 v
  refine ⟨Sym2.Mem.other hv, ?_⟩
  apply (SimpleGraph.mem_edgeSet G).mp
  rw [Sym2.other_spec hv]
  exact hF.1 _ he

/-- **A minimum edge cover realizes the edge-cover number.** If no edge cover has fewer
edges than the given one, its ordinary finite cardinality equals the extended minimum.

Source: Xu, Fan and Tan, [Introduction, p. 2](https://arxiv.org/pdf/1401.2227v1#page=2),
for the minimum-cardinality definition. -/
theorem IsEdgeCover.edgeCoverNum_eq_card {F : Finset (Sym2 V)} (hF : IsEdgeCover G F)
    (minimum : ∀ D, IsEdgeCover G D → F.card ≤ D.card) : edgeCoverNum G = F.card := by
  apply le_antisymm (iInf_le (fun C : {C : Finset (Sym2 V) // IsEdgeCover G C} =>
    (C.val.card : ℕ∞)) ⟨F, hF⟩)
  exact le_iInf fun D => by exact_mod_cast minimum D.val D.property

/-- **An isolated vertex precludes a finite edge cover.** If a vertex has no neighbor,
no collection of genuine graph edges can cover it, and the edge-cover number is infinity.

Source: Xu, Fan and Tan, [Introduction, p. 2](https://arxiv.org/pdf/1401.2227v1#page=2),
for the incidence condition in an edge cover. The no-cover conclusion follows here. -/
theorem edgeCoverNum_eq_top_of_isolated (v : V) (hv : ∀ w, ¬ G.Adj v w) : edgeCoverNum G = ⊤ := by
  apply top_unique
  apply le_iInf
  rintro ⟨F, hF⟩
  obtain ⟨w, hw⟩ := cover_has_neighbor hF v
  exact (hv w hw).elim

private theorem exists_matching_covering_bound [DecidableEq V] (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet ⊆ ↑F ∧
      (F.biUnion Sym2.toFinset).card ≤ F.card + M.edgeSet.ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⊥, fun v hv => False.elim hv, by simp, by simp⟩
  | @insert e F he ih =>
    obtain ⟨M, hM, hMF, hcard⟩ := ih fun f hf => hF f (Finset.mem_insert_of_mem hf)
    have heG := hF e (Finset.mem_insert_self ..)
    have htwo := Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet heG)
    have hcount := Finset.card_union_add_card_inter e.toFinset (F.biUnion Sym2.toFinset)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he]
    by_cases hd : Disjoint e.toFinset (F.biUnion Sym2.toFinset)
    · obtain ⟨a, b⟩ := e
      have hab : G.Adj a b := heG
      have hs : Disjoint (G.subgraphOfAdj hab).support M.support := by
        rw [support_subgraphOfAdj, Set.disjoint_left]
        rintro x hx ⟨y, hxy⟩
        have hx' : x ∈ s(a, b).toFinset := by simpa [Sym2.mem_iff] using hx
        exact Finset.disjoint_left.mp hd hx' (Finset.mem_biUnion.mpr
          ⟨s(x, y), hMF (Subgraph.mem_edgeSet.mpr hxy),
            Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩)
      refine ⟨G.subgraphOfAdj hab ⊔ M, (Subgraph.IsMatching.subgraphOfAdj hab).sup hM hs, ?_, ?_⟩
      · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.singleton_union, Finset.coe_insert]
        exact Set.insert_subset_insert hMF
      · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.singleton_union,
          Set.ncard_insert_of_notMem (fun h => he (hMF h)) (F.finite_toSet.subset hMF)]
        omega
    · refine ⟨M, hM, hMF.trans (by simp), ?_⟩
      have hpos := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      omega

/-- **A matching inside any given edge cover.** There is a matching using only edges of the
cover whose size plus the size of the cover is at least the total number of vertices.

Source: Cioni et al., [Introduction, p. 2](https://arxiv.org/pdf/2504.06762v1#page=2),
for extracting a maximum matching from a minimum cover. The bound for arbitrary covers
is proved here by counting newly encountered endpoints. -/
theorem IsEdgeCover.exists_matching [Fintype V] {F : Finset (Sym2 V)} (hF : IsEdgeCover G F) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet ⊆ ↑F ∧
      Fintype.card V ≤ F.card + M.edgeSet.ncard := by
  classical
  obtain ⟨M, hM, hMF, hcard⟩ := exists_matching_covering_bound F hF.1
  have hall : F.biUnion Sym2.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    simpa only [Finset.mem_biUnion, Sym2.mem_toFinset] using hF.2
  exact ⟨M, hM, hMF, by simpa only [hall, Finset.card_univ] using hcard⟩

/-- **Extending a matching to an edge cover with a size bound.** In a finite simple graph
with no isolated vertices, every matching is contained in a cover whose size plus the
matching size is at most the vertex count. One extra edge per exposed vertex suffices.

Source: Cioni et al., [Introduction, p. 2](https://arxiv.org/pdf/2504.06762v1#page=2),
for extending maximum matchings. The bound for every matching is derived here. -/
theorem exists_edgeCover_of_matching [Fintype V] {M : G.Subgraph} (hm : M.IsMatching)
    (hG : ∀ v, ∃ w, G.Adj v w) :
    ∃ F, IsEdgeCover G F ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧
      F.card + M.edgeSet.ncard ≤ Fintype.card V := by
  classical
  choose neighbor hneighbor using hG
  let edge (v : V) : Sym2 V := s(v, neighbor v)
  let exposed := (M.vertsᶜ).toFinset
  let extra := exposed.image edge
  refine ⟨M.edgeSet.toFinset ∪ extra, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact M.edgeSet_subset (Set.mem_toFinset.mp he)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact hneighbor v
  · intro v
    by_cases hv : v ∈ M.verts
    · let e := hm.toEdge ⟨v, hv⟩
      exact ⟨e, Finset.mem_union_left _ (Set.mem_toFinset.mpr e.property), hm.mem_coe_toEdge hv⟩
    · have hv' : v ∈ exposed := Set.mem_toFinset.mpr hv
      exact ⟨edge v, Finset.mem_union_right _ (Finset.mem_image_of_mem edge hv'),
        Sym2.mem_mk_left ..⟩
  · intro e he
    exact Finset.mem_union_left _ (Set.mem_toFinset.mpr he)
  · have hUnion := Finset.card_union_le M.edgeSet.toFinset extra
    have hImage : extra.card ≤ exposed.card := Finset.card_image_le
    have hCount : exposed.card + 2 * M.edgeSet.toFinset.card = Fintype.card V := by
      simpa only [exposed, Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using
        MathlibExt.Combinatorics.Matching.GallaiEdmonds.matching_exposed_add G hm
    rw [Set.ncard_eq_toFinset_card']
    omega


/-- **Every maximum matching extends to a minimum edge cover.** In a finite simple graph
with no isolated vertices, there is an edge cover containing the given maximum matching
whose size plus the matching size is the vertex count. No smaller edge cover exists.

Source: Cioni, Dondi, Marino, Schoeters and Silva, [Introduction, p. 2](https://arxiv.org/pdf/2504.06762v1#page=2),
for extension of a maximum matching in an ordinary static graph. -/
theorem IsMaximumMatching.exists_minimum_edgeCover [Fintype V] {M : G.Subgraph}
    (hm : IsMaximumMatching G M) (hG : ∀ v, ∃ w, G.Adj v w) :
    ∃ F, IsEdgeCover G F ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧
      F.card + M.edgeSet.ncard = Fintype.card V ∧ ∀ D, IsEdgeCover G D → F.card ≤ D.card := by
  obtain ⟨F, hc, sub, upper⟩ := exists_edgeCover_of_matching hm.isMatching hG
  have lower (D) (hD : IsEdgeCover G D) : Fintype.card V ≤ D.card + M.edgeSet.ncard := by
    obtain ⟨M', hM', _, hcard⟩ := hD.exists_matching
    exact hcard.trans (Nat.add_le_add_left (hm.le_ncard hM') _)
  refine ⟨F, hc, sub, le_antisymm upper (lower F hc), ?_⟩
  intro D hD; have := lower D hD; omega

/-- **Gallai’s matching and edge-cover identity.** In a finite simple graph with no
isolated vertices, the size of a minimum edge cover plus the size of a maximum matching
is the number of vertices. The equality also holds on the empty vertex type.

Source: Xu, Fan and Tan, [Introduction, p. 2](https://arxiv.org/pdf/1401.2227v1#page=2),
for Gallai’s identity and its no-isolated-vertices hypothesis. -/
theorem edgeCoverNum_add_matchingNum [Fintype V] (G : SimpleGraph V)
    (hG : ∀ v, ∃ w, G.Adj v w) : edgeCoverNum G + matchingNum G = Fintype.card V := by
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  obtain ⟨F, hF, _, card, hmin⟩ := hm.exists_minimum_edgeCover hG
  rw [hF.edgeCoverNum_eq_card hmin, ← hm.ncard_eq_matchingNum]
  exact_mod_cast card

/-- **Every minimum edge cover contains a maximum matching.** For a finite graph, let `F`
be an edge cover of minimum cardinality. Some maximum matching lies inside `F` and has
one edge for each vertex in excess of the number of edges in `F`.

Source: Cioni, Dondi, Marino, Schoeters and Silva, [Introduction, p. 2](https://arxiv.org/pdf/2504.06762v1#page=2),
for obtaining a maximum matching from a minimum edge cover of a static graph. -/
theorem IsEdgeCover.exists_maximum_matching_subset [Fintype V] {F : Finset (Sym2 V)}
    (hF : IsEdgeCover G F) (hmin : ∀ D, IsEdgeCover G D → F.card ≤ D.card) :
    ∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.edgeSet ⊆ (F : Set (Sym2 V)) ∧
      F.card + M.edgeSet.ncard = Fintype.card V := by
  obtain ⟨M, hm, sub, lo⟩ := hF.exists_matching
  obtain ⟨N, hn⟩ := exists_maximum_matching G
  obtain ⟨D, hd, _, size, _⟩ := hn.exists_minimum_edgeCover (cover_has_neighbor hF)
  have coverLe := hmin _ hd
  have matchLe := hn.le_ncard hm
  have eq : M.edgeSet.ncard = N.edgeSet.ncard := by omega
  exact ⟨M, ⟨hm, fun Q hQ => eq ▸ hn.le_ncard hQ⟩, sub, by omega⟩

end MathlibExt.Combinatorics.Matching
