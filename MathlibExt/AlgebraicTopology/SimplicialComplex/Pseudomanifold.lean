/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Links and normal simplicial pseudomanifolds

Definitions and lemmas promoted from the Formal-Math repository's FormalizedPapers formalization of Anders Björner and
Kathrin Vorwerk, *On the connectivity of manifold graphs*, arXiv:1207.5381v3.

Rank is the number of vertices of a facet. Mathlib stores nonempty faces. Purity, facets,
normality and the banner condition count the empty face implicitly, including in rank zero.
The link stores the nonempty faces disjoint from the linking set whose union with it is a face.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-- The link at `s`, with faces disjoint from `s` whose union with `s` belongs to `K`.
If `s` is a nonempty nonface, the link has no faces. -/
def link {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ Disjoint t s ∧ t ∪ s ∈ K}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hsub hne =>
    ⟨hne, ht.2.1.mono_left hsub,
      (K.isRelLowerSet_faces ht.2.2).2 (union_subset_union_left hsub)
        (hne.mono subset_union_left)⟩⟩

/-- The nonempty faces of a link are disjoint from the linking set and join it to form a face. -/
theorem mem_link_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {s t : Finset V} [DecidableEq V] :
    t ∈ K.link s ↔ t.Nonempty ∧ Disjoint t s ∧ t ∪ s ∈ K :=
  Iff.rfl

/-- The link at the empty face is the whole complex. -/
@[simp] theorem link_empty {V : Type*} {K : PreAbstractSimplicialComplex V} [DecidableEq V] : K.link ∅ = K := by
  apply SetLike.ext
  intro t
  simp only [mem_link_iff, disjoint_empty_right, union_empty, true_and]
  exact ⟨And.right, fun ht => ⟨(K.isRelLowerSet_faces ht).1, ht⟩⟩

/-- Taking links at disjoint sets in succession amounts to taking the link at their union. -/
theorem link_link {V : Type*} {K : PreAbstractSimplicialComplex V} {s t : Finset V}
    [DecidableEq V] (h : Disjoint t s) :
    (K.link s).link t = K.link (t ∪ s) := by
  apply SetLike.ext
  intro a
  simp only [mem_link_iff, disjoint_union_left, disjoint_union_right, union_assoc, h, and_true]
  exact ⟨fun ⟨ha, hat, _, has, hf⟩ => ⟨ha, ⟨hat, has⟩, hf⟩,
    fun ⟨ha, ⟨hat, has⟩, hf⟩ => ⟨ha, hat, ha.mono subset_union_left, has, hf⟩⟩

/-- Every face, including the implicit empty face, extends to a face of cardinality `r`. -/
def IsPure {V : Type*} (K : PreAbstractSimplicialComplex V) (r : ℕ) : Prop :=
  ∀ ⦃s⦄, (s = ∅ ∨ s ∈ K) → ∃ t, (t = ∅ ∨ t ∈ K) ∧ s ⊆ t ∧ t.card = r

/-- Purity is extension of every face to one of a fixed cardinality. -/
theorem isPure_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ} :
    K.IsPure r ↔ ∀ ⦃s : Finset V⦄, (s = ∅ ∨ s ∈ K) →
      ∃ t, (t = ∅ ∨ t ∈ K) ∧ s ⊆ t ∧ t.card = r :=
  Iff.rfl

/-- A face maximal under inclusion. The empty face is a facet of the rank-zero complex. -/
def IsFacet {V : Type*} (K : PreAbstractSimplicialComplex V) (s : Finset V) : Prop :=
  (s = ∅ ∨ s ∈ K) ∧ ∀ ⦃t⦄, (t = ∅ ∨ t ∈ K) → s ⊆ t → t = s

/-- Facets are precisely the inclusion-maximal faces, with the empty face allowed. -/
theorem isFacet_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    K.IsFacet s ↔ (s = ∅ ∨ s ∈ K) ∧
      ∀ ⦃t : Finset V⦄, (t = ∅ ∨ t ∈ K) → s ⊆ t → t = s :=
  Iff.rfl

/-- In a rank-`r` pure complex, the facets are the faces of cardinality `r`. -/
theorem isFacet_iff_of_isPure {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ}
    {s : Finset V} (hp : K.IsPure r) :
    K.IsFacet s ↔ (s = ∅ ∨ s ∈ K) ∧ s.card = r := by
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨t, ht, hst, hc⟩ := hp hs
    exact ⟨hs, (hm ht hst) ▸ hc⟩
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun {t} ht hst => ?_⟩
    obtain ⟨u, _, htu, hu⟩ := hp ht
    exact (eq_of_subset_of_card_le hst (hc.symm ▸ hu ▸ card_le_card htu)).symm

/-- Two distinct facets are adjacent when they share a face of cardinality `r - 1`
and `r` is positive. -/
def IsFacetAdjacent {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (r : ℕ)
    (s t : Finset V) : Prop :=
  K.IsFacet s ∧ K.IsFacet t ∧ s ≠ t ∧ (s ∩ t).card + 1 = r

/-- Facet adjacency records distinct facets with intersection of the specified size. -/
theorem isFacetAdjacent_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ}
    {s t : Finset V} [DecidableEq V] :
    K.IsFacetAdjacent r s t ↔ K.IsFacet s ∧ K.IsFacet t ∧ s ≠ t ∧ (s ∩ t).card + 1 = r :=
  Iff.rfl

/-- The complex has a facet, and every two facets can be joined by a chain of adjacent facets. -/
def IsStronglyConnected {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (r : ℕ) : Prop :=
  (∃ s, K.IsFacet s) ∧ ∀ ⦃s t⦄, K.IsFacet s → K.IsFacet t →
    Relation.ReflTransGen (K.IsFacetAdjacent r) s t

/-- Strong connectivity is reachability between all facets in a nonempty facet graph. -/
theorem isStronglyConnected_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ} [DecidableEq V] :
    K.IsStronglyConnected r ↔ (∃ s, K.IsFacet s) ∧ ∀ ⦃s t⦄, K.IsFacet s → K.IsFacet t →
      Relation.ReflTransGen (K.IsFacetAdjacent r) s t :=
  Iff.rfl

/-- The graph of the complex on its ambient labels, with edges the two-element faces. -/
def oneSkeleton {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x, y} ∈ K
  symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- Adjacency in the 1-skeleton means that the two distinct labels form a face. -/
theorem oneSkeleton_adj {V : Type*} {K : PreAbstractSimplicialComplex V} [DecidableEq V] {x y : V} :
    K.oneSkeleton.Adj x y ↔ x ≠ y ∧ {x, y} ∈ K :=
  Iff.rfl

/-- The 1-skeleton induced on any subset of a face is preconnected. -/
theorem preconnected_oneSkeleton_induce_of_subset {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) {F s : Finset V} (hF : F = ∅ ∨ F ∈ K) (hs : s ⊆ F) :
    (K.oneSkeleton.induce (s : Set V)).Preconnected := by
  have hcl : K.oneSkeleton.IsClique (s : Set V) := by
    intro x hx y hy hxy
    rcases hF with rfl | hF
    · exact (notMem_empty x (hs hx)).elim
    · exact ⟨hxy, (K.isRelLowerSet_faces hF).2
        (insert_subset_iff.mpr ⟨hs hx, singleton_subset_iff.mpr (hs hy)⟩) (insert_nonempty _ _)⟩
  rw [SimpleGraph.induce_eq_top.mpr hcl]
  exact SimpleGraph.preconnected_top

/-- A normal simplicial pseudomanifold of rank `r` is pure and strongly connected, has exactly
two one-vertex extensions at each ridge, and has connected links at faces of codimension at
least two. Link connectivity uses only the vertices actually belonging to the link. -/
def IsNormalPseudomanifold {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (r : ℕ) :
    Prop :=
  K.IsPure r ∧
  (∀ ⦃s⦄, (s = ∅ ∨ s ∈ K) → s.card + 1 = r →
    ∃ a b, a ≠ b ∧ a ∉ s ∧ b ∉ s ∧
      ∀ v, v ∉ s → (insert v s ∈ K ↔ v = a ∨ v = b)) ∧
  K.IsStronglyConnected r ∧
  (∀ ⦃s⦄, (s = ∅ ∨ s ∈ K) → s.card + 2 ≤ r →
    ((K.link s).oneSkeleton.induce {v | {v} ∈ K.link s}).Connected)

/-- Purity, the two-extension condition, strong connectivity and connected links
characterize normal simplicial pseudomanifolds. -/
theorem isNormalPseudomanifold_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ} [DecidableEq V] :
    K.IsNormalPseudomanifold r ↔ K.IsPure r ∧
      (∀ ⦃s : Finset V⦄, (s = ∅ ∨ s ∈ K) → s.card + 1 = r →
        ∃ a b, a ≠ b ∧ a ∉ s ∧ b ∉ s ∧
          ∀ v, v ∉ s → (insert v s ∈ K ↔ v = a ∨ v = b)) ∧
      K.IsStronglyConnected r ∧
      (∀ ⦃s : Finset V⦄, (s = ∅ ∨ s ∈ K) → s.card + 2 ≤ r →
        ((K.link s).oneSkeleton.induce {v | {v} ∈ K.link s}).Connected) :=
  Iff.rfl

/-- Every vertex of a stored face has its singleton in the complex. -/
private theorem singleton_mem_of_mem {V : Type*} (K : PreAbstractSimplicialComplex V)
    {s : Finset V} {v : V} (hs : s ∈ K) (hv : v ∈ s) : {v} ∈ K :=
  (K.isRelLowerSet_faces hs).2 (singleton_subset_iff.mpr hv) (singleton_nonempty v)

/-- Every face of a rank-`r` pure complex has at most `r` vertices. -/
theorem IsPure.face_card_le {V : Type*} {K : PreAbstractSimplicialComplex V}
    {r : ℕ} {s : Finset V} (hp : K.IsPure r) (hs : s = ∅ ∨ s ∈ K) : s.card ≤ r := by
  obtain ⟨t, _, hst, ht⟩ := hp hs
  exact ht ▸ card_le_card hst

/-- Every face of a pure complex is contained in a facet. -/
theorem IsPure.exists_facet_superset {V : Type*} {K : PreAbstractSimplicialComplex V}
    {r : ℕ} {s : Finset V} (hp : K.IsPure r) (hs : s = ∅ ∨ s ∈ K) :
    ∃ F, K.IsFacet F ∧ s ⊆ F := by
  obtain ⟨F, hF, hsub, hc⟩ := hp hs
  exact ⟨F, (isFacet_iff_of_isPure hp).mpr ⟨hF, hc⟩, hsub⟩

/-- A pure complex has a facet, including the empty facet in rank zero. -/
theorem IsPure.exists_facet {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ}
    (hp : K.IsPure r) : ∃ F, K.IsFacet F := by
  obtain ⟨F, hF, _⟩ := hp.exists_facet_superset (Or.inl rfl)
  exact ⟨F, hF⟩

/-- A pure complex of positive rank has a vertex. -/
theorem IsPure.vertices_nonempty {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ}
    (hp : K.IsPure r) (hr : 0 < r) : {v : V | {v} ∈ K}.Nonempty := by
  obtain ⟨F, hF⟩ := hp.exists_facet
  obtain ⟨hF, hc⟩ := (isFacet_iff_of_isPure hp).mp hF
  have hne : F.Nonempty := card_pos.mp (hc ▸ hr)
  have hFK := hF.resolve_left hne.ne_empty
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, K.singleton_mem_of_mem hFK hv⟩

/-- A link is a subcomplex of the original complex. -/
theorem link_le {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    K.link s ≤ K := by
  intro t ht
  exact (K.isRelLowerSet_faces ht.2.2).2 subset_union_left ht.1

/-- Every vertex of a link is a vertex of the original complex. -/
theorem link_vertices_subset {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (s : Finset V) : {v : V | {v} ∈ K.link s} ⊆ {v : V | {v} ∈ K} :=
  fun _ hv => link_le K s hv

private theorem link_faceWithEmpty_iff {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {s t : Finset V} (hs : s = ∅ ∨ s ∈ K) :
    t = ∅ ∨ t ∈ K.link s ↔ Disjoint t s ∧ (t ∪ s = ∅ ∨ t ∪ s ∈ K) := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [hs]
  · have hts := ht.mono (subset_union_left (s₂ := s))
    simp only [ht.ne_empty, hts.ne_empty, false_or, mem_link_iff, ht, true_and]

/-- The link at a face of a pure complex is pure, with rank reduced by the size of the face. -/
theorem IsPure.link {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {r : ℕ} {s : Finset V} (hp : K.IsPure r) (hs : s = ∅ ∨ s ∈ K) :
    (K.link s).IsPure (r - s.card) := by
  intro a ha
  obtain ⟨hdisj, has⟩ := (link_faceWithEmpty_iff hs).mp ha
  obtain ⟨F, hF, haF, hc⟩ := hp has
  have hsF : s ⊆ F := subset_union_right.trans haF
  refine ⟨F \ s, (link_faceWithEmpty_iff hs).mpr ⟨sdiff_disjoint, ?_⟩, ?_, ?_⟩
  · simpa only [sdiff_union_of_subset hsF] using hF
  · intro v hv
    exact mem_sdiff.mpr ⟨haF (mem_union_left _ hv), disjoint_left.mp hdisj hv⟩
  · rw [card_sdiff_of_subset hsF, hc]

/-- The vertices in the link at `{x}` are precisely the neighbors of `x` in the 1-skeleton. -/
theorem mem_vertex_link_iff {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {x y : V} : ({y} : Finset V) ∈ K.link {x} ↔ K.oneSkeleton.Adj x y := by
  simp [mem_link_iff, oneSkeleton_adj, pair_comm, ne_comm]

/-- A vertex does not belong to its own link. -/
theorem vertex_not_mem_link {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (x : V) : ({x} : Finset V) ∉ K.link {x} := by
  simp [mem_vertex_link_iff]

/-- The facets of a link are disjoint from the linking face and form facets when adjoined to it. -/
theorem isFacet_link_iff {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {s t : Finset V} (hs : s = ∅ ∨ s ∈ K) :
    (K.link s).IsFacet t ↔ Disjoint t s ∧ K.IsFacet (t ∪ s) := by
  constructor
  · rintro ⟨ht, hmax⟩
    obtain ⟨hd, hts⟩ := (link_faceWithEmpty_iff hs).mp ht
    refine ⟨hd, hts, fun {u} hu htu => ?_⟩
    have hsu : s ⊆ u := subset_union_right.trans htu
    have heu : u \ s ∪ s = u := sdiff_union_of_subset hsu
    have he : u \ s = t := hmax ((link_faceWithEmpty_iff hs).mpr
      ⟨sdiff_disjoint, by simpa only [heu] using hu⟩)
      (fun v hv => mem_sdiff.mpr ⟨htu (mem_union_left _ hv), disjoint_left.mp hd hv⟩)
    rw [← heu, he]
  · rintro ⟨hd, hf, hmax⟩
    refine ⟨(link_faceWithEmpty_iff hs).mpr ⟨hd, hf⟩, fun {u} hu htu => ?_⟩
    obtain ⟨hdu, hus⟩ := (link_faceWithEmpty_iff hs).mp hu
    have he := hmax hus (union_subset_union_left htu)
    exact Subset.antisymm (fun v hv => (mem_union.mp (he ▸ mem_union_left s hv)).resolve_right
      (disjoint_left.mp hdu hv)) htu

/-- A facet adjacency in the link at `{x}` lifts by adjoining `x` to both facets. -/
theorem IsFacetAdjacent.lift_link {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {r : ℕ} {F G : Finset V} {x : V} (h : (K.link {x}).IsFacetAdjacent (r - 1) F G) :
    K.IsFacetAdjacent r (F ∪ {x}) (G ∪ {x}) := by
  have hx : ({x} : Finset V) ∈ K := by
    rcases h.1.1 with hF | hF
    · have hG := h.2.1.1.resolve_left (fun hg => h.2.2.1 (hF.trans hg.symm))
      exact (K.isRelLowerSet_faces hG.2.2).2 subset_union_right (singleton_nonempty x)
    · exact (K.isRelLowerSet_faces hF.2.2).2 subset_union_right (singleton_nonempty x)
  have hF := (isFacet_link_iff (Or.inr hx)).mp h.1
  have hG := (isFacet_link_iff (Or.inr hx)).mp h.2.1
  have hxF : x ∉ F := by simpa using hF.1
  have hxG : x ∉ G := by simpa using hG.1
  refine ⟨hF.2, hG.2, ?_, ?_⟩
  · intro he
    apply h.2.2.1
    have he' := congrArg (fun a : Finset V => a.erase x) he
    simpa [hxF, hxG] using he'
  · have he : (F ∪ {x}) ∩ (G ∪ {x}) = insert x (F ∩ G) := by
      ext v
      simp only [mem_inter, mem_union, mem_singleton, mem_insert]
      tauto
    rw [he, card_insert_of_notMem (fun hv => hxF (mem_inter.mp hv).1)]
    have := h.2.2.2
    omega

/-- A chain of adjacent facets in the link at `{x}` lifts by adjoining `x` to each facet. -/
theorem IsFacetAdjacent.lift_link_path {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {r : ℕ} {F G : Finset V} {x : V}
    (h : Relation.ReflTransGen ((K.link {x}).IsFacetAdjacent (r - 1)) F G) :
    Relation.ReflTransGen (K.IsFacetAdjacent r) (F ∪ {x}) (G ∪ {x}) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (IsFacetAdjacent.lift_link (r := r) he)

/-- Connected links of codimension at least two remain connected after taking a link. -/
theorem connected_links_link {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {r : ℕ} {s t : Finset V}
    (hn : ∀ ⦃a : Finset V⦄, (a = ∅ ∨ a ∈ K) → a.card + 2 ≤ r →
      ((K.link a).oneSkeleton.induce {v | {v} ∈ K.link a}).Connected)
    (hs : s = ∅ ∨ s ∈ K) (ht : t = ∅ ∨ t ∈ K.link s) (hc : t.card + 2 ≤ r - s.card) :
    (((K.link s).link t).oneSkeleton.induce {v | {v} ∈ (K.link s).link t}).Connected := by
  obtain ⟨hd, hts⟩ := (link_faceWithEmpty_iff hs).mp ht
  rw [link_link hd]
  apply hn hts
  rw [card_union_of_disjoint hd]
  omega

/-- The 1-skeleton of a normal pseudomanifold of rank at least two is connected on its vertices. -/
theorem IsNormalPseudomanifold.connected_oneSkeleton {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {r : ℕ} (hK : K.IsNormalPseudomanifold r) (hr : 2 ≤ r) :
    (K.oneSkeleton.induce {v | {v} ∈ K}).Connected := by
  have h := hK.2.2.2 (Or.inl rfl) (by simpa using hr)
  rw [link_empty] at h
  exact h

/-- Purity and connected links of codimension at least two imply strong connectivity
of the facet graph. -/
theorem IsStronglyConnected.of_isPure_of_connected_links {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {r : ℕ} (hp : K.IsPure r)
    (hn : ∀ ⦃s : Finset V⦄, (s = ∅ ∨ s ∈ K) → s.card + 2 ≤ r →
      ((K.link s).oneSkeleton.induce {v | {v} ∈ K.link s}).Connected) :
    K.IsStronglyConnected r := by
  induction r using Nat.strong_induction_on generalizing K with
  | ind r ih =>
    refine ⟨hp.exists_facet, ?_⟩
    intro F G hF hG
    have hcF := ((isFacet_iff_of_isPure hp).mp hF).2
    have hcG := ((isFacet_iff_of_isPure hp).mp hG).2
    by_cases hr0 : r = 0
    · rw [card_eq_zero.mp (hcF.trans hr0), card_eq_zero.mp (hcG.trans hr0)]
    by_cases hr1 : r = 1
    · by_cases he : F = G
      · rw [he]
      apply Relation.ReflTransGen.single
      refine ⟨hF, hG, he, ?_⟩
      obtain ⟨a, rfl⟩ := card_eq_one.mp (hcF.trans hr1)
      obtain ⟨b, rfl⟩ := card_eq_one.mp (hcG.trans hr1)
      have hab : a ≠ b := fun hab => he (hab ▸ rfl)
      simp [hr1, hab]
    have hr : 2 ≤ r := by omega
    have hv : ∀ ⦃v : V⦄ ⦃A B : Finset V⦄, K.IsFacet A → K.IsFacet B →
        v ∈ A → v ∈ B → Relation.ReflTransGen (K.IsFacetAdjacent r) A B := by
      intro v A B hA hB hvA hvB
      have hAmem := hA.1.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hvA⟩)
      have hvK := K.singleton_mem_of_mem hAmem hvA
      have hlp : (K.link {v}).IsPure (r - 1) := by simpa using hp.link (Or.inr hvK)
      have hls := ih (r - 1) (by omega) hlp (fun {_} ht hc =>
        connected_links_link hn (Or.inr hvK) ht (by simpa using hc))
      have hAe : (K.link {v}).IsFacet (A.erase v) := by
        apply (isFacet_link_iff (Or.inr hvK)).mpr
        refine ⟨by simp, ?_⟩
        simpa [hvA] using hA
      have hBe : (K.link {v}).IsFacet (B.erase v) := by
        apply (isFacet_link_iff (Or.inr hvK)).mpr
        refine ⟨by simp, ?_⟩
        simpa [hvB] using hB
      have hpath := IsFacetAdjacent.lift_link_path (r := r) (hls.2 hAe hBe)
      simpa [hvA, hvB] using hpath
    have hconn : (K.oneSkeleton.induce {v | {v} ∈ K}).Connected := by
      have h0 := hn (Or.inl rfl) (by simpa using hr)
      rw [link_empty] at h0
      exact h0
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨v, hvG⟩ := card_pos.mp (show 0 < G.card by omega)
    have huK := K.singleton_mem_of_mem
      (hF.1.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨u, hu⟩)) hu
    have hvK := K.singleton_mem_of_mem
      (hG.1.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hvG⟩)) hvG
    have hreach := hconn.preconnected ⟨u, huK⟩ ⟨v, hvK⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have htransfer : ∀ ⦃w : {x : V // ({x} : Finset V) ∈ K}⦄,
        Relation.ReflTransGen (K.oneSkeleton.induce {x | {x} ∈ K}).Adj ⟨u, huK⟩ w →
        ∀ ⦃H : Finset V⦄, K.IsFacet H → w.1 ∈ H → Relation.ReflTransGen (K.IsFacetAdjacent r) F H := by
      intro w hw
      induction hw with
      | refl => exact fun {H} hH huH => hv hF hH hu huH
      | @tail w q _ he ihw =>
        intro H hH hqH
        obtain ⟨A, hAf, heA⟩ := hp.exists_facet_superset (Or.inr he.2)
        have hwA : w.1 ∈ A := heA (by simp)
        have hqA : q.1 ∈ A := heA (by simp)
        exact (ihw hAf hwA).trans (hv hAf hH hqA hqH)
    exact htransfer hreach hG hvG

/-- The link at a face of a normal pseudomanifold is a normal pseudomanifold. Its rank drops
by the cardinality of the linking face. -/
theorem IsNormalPseudomanifold.link {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {r : ℕ} {s : Finset V}
    (hK : K.IsNormalPseudomanifold r) (hs : s = ∅ ∨ s ∈ K) :
    (K.link s).IsNormalPseudomanifold (r - s.card) := by
  have hlp := hK.1.link hs
  have hln : ∀ ⦃t : Finset V⦄, (t = ∅ ∨ t ∈ K.link s) → t.card + 2 ≤ r - s.card →
      (((K.link s).link t).oneSkeleton.induce {v | {v} ∈ (K.link s).link t}).Connected :=
    fun {_} ht hc => connected_links_link hK.2.2.2 hs ht hc
  refine ⟨hlp, ?_, .of_isPure_of_connected_links hlp hln, hln⟩
  intro t ht hc
  have hsr := hK.1.face_card_le hs
  obtain ⟨hd, hts⟩ := (link_faceWithEmpty_iff hs).mp ht
  have hc' : (t ∪ s).card + 1 = r := by
    rw [card_union_of_disjoint hd]
    omega
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.1 hts hc'
  have hat : a ∉ t := fun hv => ha (mem_union_left _ hv)
  have has : a ∉ s := fun hv => ha (mem_union_right _ hv)
  have hbt : b ∉ t := fun hv => hb (mem_union_left _ hv)
  have hbs : b ∉ s := fun hv => hb (mem_union_right _ hv)
  refine ⟨a, b, hab, hat, hbt, ?_⟩
  intro v hvt
  constructor
  · intro hv
    have hvs : v ∉ s := disjoint_left.mp hv.2.1 (mem_insert_self _ _)
    apply (he v (by simp [hvt, hvs])).mp
    simpa [insert_union] using hv.2.2
  · intro hv
    have hvs : v ∉ s := by rcases hv with rfl | rfl <;> assumption
    refine ⟨insert_nonempty _ _, by simpa using And.intro hvs hd, ?_⟩
    simpa [insert_union] using (he v (by simp [hvt, hvs])).mpr hv

/-- A positive-rank normal pseudomanifold has at least `r + 1` actual vertices. -/
theorem IsNormalPseudomanifold.le_encard_vertices {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {r : ℕ} (hK : K.IsNormalPseudomanifold r) (hr : 0 < r) :
    ↑(r + 1) ≤ Set.encard {v : V | {v} ∈ K} := by
  obtain ⟨F, hF⟩ := hK.1.exists_facet
  have hc := ((isFacet_iff_of_isPure hK.1).mp hF).2
  have hne : F.Nonempty := card_pos.mp (hc ▸ hr)
  have hFK := hF.1.resolve_left hne.ne_empty
  obtain ⟨x, hx⟩ := hne
  have heF : F.erase x = ∅ ∨ F.erase x ∈ K := by
    rcases (F.erase x).eq_empty_or_nonempty with he | he
    · exact Or.inl he
    · exact Or.inr ((K.isRelLowerSet_faces hFK).2 (erase_subset _ _) he)
  have hec : (F.erase x).card + 1 = r := by
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.1 heF hec
  have hxv := (he x (notMem_erase x F)).mp (by simpa [hx] using hFK)
  obtain ⟨w, hwx, hw, hwK⟩ : ∃ w, w ≠ x ∧ w ∉ F.erase x ∧ insert w (F.erase x) ∈ K := by
    rcases hxv with rfl | rfl
    · exact ⟨b, hab.symm, hb, (he b hb).mpr (Or.inr rfl)⟩
    · exact ⟨a, hab, ha, (he a ha).mpr (Or.inl rfl)⟩
  have hwF : w ∉ F := fun hwF => hw (mem_erase.mpr ⟨hwx, hwF⟩)
  have hsub : (↑(insert w F) : Set V) ⊆ {v : V | {v} ∈ K} := by
    intro v hv
    rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv
    · exact K.singleton_mem_of_mem hwK (mem_insert_self _ _)
    · exact K.singleton_mem_of_mem hFK hv
  have hle := Set.encard_le_encard hsub
  rwa [Set.encard_coe_eq_coe_finsetCard, card_insert_of_notMem hwF, hc] at hle

/-- Every critical `r`-clique on actual vertices spans a face and no set of `r + 1` labels
has all its one-vertex deletions as faces. A clique is critical if one deletion is a face. -/
def IsBanner {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (r : ℕ) : Prop :=
  (∀ ⦃s : Finset V⦄, s.card = r → K.oneSkeleton.IsClique (s : Set V) → (∀ x ∈ s, {x} ∈ K) →
    (∃ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K) → s = ∅ ∨ s ∈ K) ∧
  ¬ ∃ s : Finset V, s.card = r + 1 ∧ ∀ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K

/-- The banner condition is the conjunction of spanning for critical cliques and the
forbidden-boundary condition. -/
theorem isBanner_iff {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ} [DecidableEq V] :
    K.IsBanner r ↔
      (∀ ⦃s : Finset V⦄, s.card = r → K.oneSkeleton.IsClique (s : Set V) →
        (∀ x ∈ s, {x} ∈ K) → (∃ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K) → s = ∅ ∨ s ∈ K) ∧
      ¬ ∃ s : Finset V, s.card = r + 1 ∧ ∀ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K :=
  Iff.rfl

/-- The complex consists of the nonempty proper faces of a triangle. -/
def IsTriangleBoundary {V : Type*} (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ s : Finset V, s.card = 3 ∧ ∀ t, t ∈ K ↔ t.Nonempty ∧ t ⊆ s ∧ t.card ≤ 2

/-- The triangle boundary has exactly the singleton and pair faces on three labels. -/
theorem isTriangleBoundary_iff {V : Type*} {K : PreAbstractSimplicialComplex V} :
    K.IsTriangleBoundary ↔
      ∃ s : Finset V, s.card = 3 ∧ ∀ t, t ∈ K ↔ t.Nonempty ∧ t ⊆ s ∧ t.card ≤ 2 :=
  Iff.rfl

/-- The least `j` for which every link at a face of cardinality `j` is banner of rank
`r - j` or is a triangle boundary. A pure complex of rank `r` has such an index.
The value is zero if there is no qualifying index. -/
noncomputable def bannerNumber {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (r : ℕ) : ℕ :=
  sInf {j : ℕ | ∀ s, (s = ∅ ∨ s ∈ K) → s.card = j →
    (K.link s).IsBanner (r - j) ∨ (K.link s).IsTriangleBoundary}

/-- At the banner number of a pure complex, each link of the indicated face size
is banner or a triangle boundary. -/
theorem bannerNumber_property {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ}
    [DecidableEq V] (hp : K.IsPure r) :
    ∀ s, (s = ∅ ∨ s ∈ K) → s.card = K.bannerNumber r →
      (K.link s).IsBanner (r - K.bannerNumber r) ∨ (K.link s).IsTriangleBoundary := by
  refine csInf_mem (s := {j : ℕ | ∀ s, (s = ∅ ∨ s ∈ K) → s.card = j →
    (K.link s).IsBanner (r - j) ∨ (K.link s).IsTriangleBoundary}) ?_
  refine ⟨r + 1, ?_⟩
  intro s hs hc
  obtain ⟨t, _, hst, ht⟩ := hp hs
  have hle := card_le_card hst
  omega

/-- Any face size at which every link is banner or a triangle boundary bounds the banner
number from above. -/
theorem bannerNumber_le {V : Type*} {K : PreAbstractSimplicialComplex V} {r : ℕ} [DecidableEq V] {j : ℕ}
    (hj : ∀ s, (s = ∅ ∨ s ∈ K) → s.card = j →
      (K.link s).IsBanner (r - j) ∨ (K.link s).IsTriangleBoundary) :
    K.bannerNumber r ≤ j :=
  csInf_le' hj

end PreAbstractSimplicialComplex
