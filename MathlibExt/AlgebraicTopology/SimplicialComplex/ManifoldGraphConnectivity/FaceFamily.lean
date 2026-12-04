/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Face families in the proof of the manifold graph bound

Private lemmas promoted from the Formal-Math repository's FormalizedPapers formalization of Anders Björner
and Kathrin Vorwerk, *On the connectivity of manifold graphs*, arXiv:1207.5381v3. The copied
induction uses downward-closed face families with the empty face included. The public interface
uses Mathlib complexes.
-/

-- This file is an implementation dependency loaded only by the bound proof.
set_option linter.privateModule false

open Finset

namespace PseudomanifoldProof

/-- A family of faces (finite vertex sets) on `V`. `IsComplex` makes it an abstract simplicial
complex; unlike Mathlib's `AbstractSimplicialComplex`, the empty face is included. -/
private abbrev FaceSet (V : Type*) := Set (Finset V)

/-- `K` is a simplicial complex: it contains the empty face and is closed under subsets. -/
private def IsComplex {V : Type*} (K : FaceSet V) : Prop :=
  ∅ ∈ K ∧ ∀ ⦃s⦄, s ∈ K → ∀ ⦃t⦄, t ⊆ s → t ∈ K

/-- `K` is pure with facets of exactly `r` vertices (dimension `r - 1`): every face lies in a
face with `r` vertices. -/
private def IsPure {V : Type*} (K : FaceSet V) (r : ℕ) : Prop :=
  ∀ ⦃s⦄, s ∈ K → ∃ t ∈ K, s ⊆ t ∧ t.card = r

/-- The vertices of `K`: the elements `x` with `{x} ∈ K`. -/
private noncomputable def vertices {V : Type*} [Fintype V]
    (K : FaceSet V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => {x} ∈ K)

/-- The link of `s` in `K`: the faces `t` disjoint from `s` with `t ∪ s ∈ K`
(Section 2.1 of the paper). -/
private def link {V : Type*} [DecidableEq V] (K : FaceSet V) (s : Finset V) : FaceSet V :=
  {t | Disjoint t s ∧ t ∪ s ∈ K}

/-- `s` is a facet (maximal face) of `K`. -/
private def Facet {V : Type*} (K : FaceSet V) (s : Finset V) : Prop :=
  s ∈ K ∧ ∀ ⦃t⦄, t ∈ K → s ⊆ t → t = s

/-- Adjacency in the facet graph of a complex with `r`-vertex facets: distinct facets sharing
a face with `r - 1` vertices. -/
private def FacetStep {V : Type*} [DecidableEq V] (K : FaceSet V) (r : ℕ)
    (s t : Finset V) : Prop :=
  Facet K s ∧ Facet K t ∧ s ≠ t ∧ (s ∩ t).card + 1 = r

/-- `K` is strongly connected: it has a facet and its facet graph is connected. -/
private def StronglyConnected {V : Type*} [DecidableEq V] (K : FaceSet V) (r : ℕ) : Prop :=
  (∃ s, Facet K s) ∧ ∀ ⦃s t⦄, Facet K s → Facet K t →
    Relation.ReflTransGen (FacetStep K r) s t

/-- An edge of `K` between two distinct vertices of `U`. -/
private def Step {V : Type*} [DecidableEq V] (K : FaceSet V) (U : Finset V)
    (x y : V) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ {x, y} ∈ K

/-- Any two vertices of `U` are joined by a path of edges of `K` inside `U`. -/
private def PreconnectedOn {V : Type*} [DecidableEq V] (K : FaceSet V)
    (U : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → Relation.ReflTransGen (Step K U) x y

/-- The graph of `K` induced on `U` is connected (in particular `U` is nonempty). -/
private def ConnectedOn {V : Type*} [DecidableEq V] (K : FaceSet V)
    (U : Finset V) : Prop :=
  U.Nonempty ∧ PreconnectedOn K U

/-- `K` is a normal simplicial pseudomanifold whose facets have `r` vertices, i.e. of dimension
`d = r - 1` (Section 2.1): a pure complex in which every face with `r - 1` vertices lies in
exactly two facets, which is strongly connected, and in which every link of dimension at least
one (a face with at most `r - 2` vertices) is connected. -/
private def NormalPseudomanifold {V : Type*} [Fintype V] [DecidableEq V]
    (K : FaceSet V) (r : ℕ) : Prop :=
  IsComplex K ∧ IsPure K r ∧
  (∀ ⦃s⦄, s ∈ K → s.card + 1 = r →
    ∃ a b, a ≠ b ∧ a ∉ s ∧ b ∉ s ∧
      ∀ v, v ∉ s → (insert v s ∈ K ↔ v = a ∨ v = b)) ∧
  StronglyConnected K r ∧
  (∀ ⦃s⦄, s ∈ K → s.card + 2 ≤ r →
    ConnectedOn (link K s) (vertices (link K s)))

/-- `s` is a clique of `K` (Definition 3.1): every pair of its vertices is a face. -/
private def Clique {V : Type*} [DecidableEq V] (K : FaceSet V) (s : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → {x, y} ∈ K

/-- `K`, with facets of `r` vertices, is banner (Definition 3.3): every critical `r`-clique
(one with `s \ {x} ∈ K` for some `x ∈ s`) is spanning (`s ∈ K`), and `K` does not contain
the boundary of an `r`-dimensional simplex (an `(r + 1)`-set all of whose `r`-subsets are
faces). -/
private def Banner {V : Type*} [DecidableEq V] (K : FaceSet V) (r : ℕ) : Prop :=
  (∀ ⦃s⦄, s.card = r → Clique K s → (∃ x ∈ s, s.erase x ∈ K) → s ∈ K) ∧
  ¬ ∃ s : Finset V, s.card = r + 1 ∧ ∀ x ∈ s, s.erase x ∈ K

/-- `K` is the cycle `C₃`, the boundary complex of a triangle. -/
private def IsTriangle {V : Type*} (K : FaceSet V) : Prop :=
  ∃ s : Finset V, s.card = 3 ∧ ∀ t, t ∈ K ↔ t ⊆ s ∧ t.card ≤ 2

/-- The banner number `b_Δ` of `K` with facets of `r` vertices (Definition 5.1): the least `j`
such that the link of every face with `j` vertices is banner or `C₃`. The link of a face with
`j` vertices has facets of `r - j` vertices. -/
private noncomputable def bannerNumber {V : Type*} [DecidableEq V]
    (K : FaceSet V) (r : ℕ) : ℕ :=
  sInf {j : ℕ | ∀ s ∈ K, s.card = j → Banner (link K s) (r - j) ∨
    IsTriangle (link K s)}

/-- Integer-indexed vertex connectivity of the graph of `K` on its vertex set, used inside the
proof. `VertexConnected K k` holds when `K` has more than `k` vertices and deleting fewer than
`k` of them leaves a connected graph. -/
private def VertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    (K : FaceSet V) (k : ℤ) : Prop :=
  k < (vertices K).card ∧ ∀ S : Finset V, S ⊆ vertices K → (S.card : ℤ) < k →
    ConnectedOn K (vertices K \ S)

/-- The graph `𝒢(Δ)` (1-skeleton) of `K`: distinct `x` and `y` are adjacent when `{x, y}` is
a face. -/
private def skeleton {V : Type*} [DecidableEq V] (K : FaceSet V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x, y} ∈ K
  symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

private lemma mem_vertices {V : Type*} [Fintype V] {K : FaceSet V} {x : V} : x ∈ vertices K ↔ {x} ∈ K := by
  classical
  simp [vertices]

private lemma face_vertices {V : Type*} [Fintype V] {K : FaceSet V} {s : Finset V}
    (hK : IsComplex K) (hs : s ∈ K) : s ⊆ vertices K := by
  intro x hx
  exact mem_vertices.mpr (hK.2 hs (singleton_subset_iff.mpr hx))

private lemma face_card_le {V : Type*} {K : FaceSet V} {r : ℕ} {s : Finset V}
    (hp : IsPure K r) (hs : s ∈ K) : s.card ≤ r := by
  obtain ⟨t, _, hst, ht⟩ := hp hs
  exact ht ▸ card_le_card hst

private lemma banner_candidates_nonempty {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} (hp : IsPure K r) :
    ({j : ℕ | ∀ s ∈ K, s.card = j → Banner (link K s) (r - j) ∨
      IsTriangle (link K s)} : Set ℕ).Nonempty := by
  refine ⟨r + 1, ?_⟩
  intro s hs hc
  have := face_card_le hp hs
  omega

/-- Characteristic property of the banner number (Definition 5.1): for a pure complex `K` with
facets of `r` vertices, the link of every face with `bannerNumber K r` vertices is banner (with
facets of `r - bannerNumber K r` vertices) or `C₃`. -/
private lemma banner_number_property {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} (hp : IsPure K r) :
    ∀ s ∈ K, s.card = bannerNumber K r →
      Banner (link K s) (r - bannerNumber K r) ∨ IsTriangle (link K s) := by
  exact csInf_mem (banner_candidates_nonempty hp)

/-- Minimality of the banner number (Definition 5.1): if the link of every face with `j`
vertices is banner (with facets of `r - j` vertices) or `C₃`, then `bannerNumber K r ≤ j`. -/
private lemma banner_number_le {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} {j : ℕ}
    (hj : ∀ s ∈ K, s.card = j → Banner (link K s) (r - j) ∨ IsTriangle (link K s)) :
    bannerNumber K r ≤ j := by
  exact csInf_le' hj

private lemma facet_iff {V : Type*} {K : FaceSet V} {r : ℕ} {s : Finset V}
    (hp : IsPure K r) : Facet K s ↔ s ∈ K ∧ s.card = r := by
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨t, ht, hst, hc⟩ := hp hs
    exact ⟨hs, (hm ht hst) ▸ hc⟩
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun {t} ht hst => ?_⟩
    exact (eq_of_subset_of_card_le hst (by simpa [hc] using face_card_le hp ht)).symm

private lemma exists_facet {V : Type*} {K : FaceSet V} {r : ℕ}
    (hK : IsComplex K) (hp : IsPure K r) : ∃ F, Facet K F := by
  obtain ⟨F, hF, _, hc⟩ := hp hK.1
  exact ⟨F, (facet_iff hp).mpr ⟨hF, hc⟩⟩

private lemma extend_face {V : Type*} {K : FaceSet V} {r : ℕ} {s : Finset V} (hp : IsPure K r) (hs : s ∈ K) :
    ∃ F, Facet K F ∧ s ⊆ F := by
  obtain ⟨F, hF, hsF, hc⟩ := hp hs
  exact ⟨F, (facet_iff hp).mpr ⟨hF, hc⟩, hsF⟩

private lemma link_complex {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V}
    (hK : IsComplex K) (hs : s ∈ K) : IsComplex (link K s) := by
  refine ⟨by simpa [link] using hs, ?_⟩
  intro a ha b hba
  exact ⟨ha.1.mono_left hba, hK.2 ha.2 (union_subset_union_left hba)⟩

private lemma link_face {V : Type*} [DecidableEq V] {K : FaceSet V} {s t : Finset V}
    (hK : IsComplex K) (ht : t ∈ link K s) : t ∈ K :=
  hK.2 ht.2 subset_union_left

private lemma link_pure {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} {s : Finset V}
    (hp : IsPure K r) (_hs : s ∈ K) : IsPure (link K s) (r - s.card) := by
  intro a ha
  obtain ⟨F, hF, haF, hc⟩ := hp ha.2
  have hsF : s ⊆ F := subset_union_right.trans haF
  refine ⟨F \ s, ?_, ?_, ?_⟩
  · exact ⟨sdiff_disjoint, by simpa [sdiff_union_of_subset hsF] using hF⟩
  · intro v hv
    exact mem_sdiff.mpr ⟨haF (mem_union_left _ hv), disjoint_left.mp ha.1 hv⟩
  · rw [card_sdiff_of_subset hsF, hc]

private lemma link_empty {V : Type*} [DecidableEq V] {K : FaceSet V} : link K ∅ = K := by
  ext t
  simp [link]

private lemma link_link {V : Type*} [DecidableEq V] {K : FaceSet V} {s t : Finset V}
    (h : Disjoint t s) : link (link K s) t = link K (t ∪ s) := by
  ext a
  simp only [link, Set.mem_ofPred_eq, disjoint_union_left, disjoint_union_right,
    union_assoc]
  tauto

private lemma link_vertices_subset {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {s : Finset V} (hK : IsComplex K) : vertices (link K s) ⊆ vertices K := by
  intro v hv
  exact mem_vertices.mpr (link_face hK (mem_vertices.mp hv))

private lemma mem_vertex_link {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x y : V} : y ∈ vertices
    (link K {x}) ↔ y ≠ x ∧ {x, y} ∈ K := by
  rw [mem_vertices]
  simp [link, pair_comm, ne_comm]

private lemma vertex_not_in_link {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x : V} : x ∉ vertices
    (link K {x}) := by
  simp [mem_vertex_link]

private lemma step_symm {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V} {x y : V}
    (h : Step K s x y) : Step K s y x := by
  exact ⟨h.2.1, h.1, h.2.2.1.symm, by simpa [pair_comm] using h.2.2.2⟩

private lemma reach_symm {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V} {x y : V}
    (h : Relation.ReflTransGen (Step K s) x y) :
    Relation.ReflTransGen (Step K s) y x := by
  induction h with
  | refl => exact .refl
  | tail h hstep ih => exact (Relation.ReflTransGen.single (step_symm hstep)).trans ih

private lemma reach_edge {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : {x, y} ∈ K) :
    Relation.ReflTransGen (Step K s) x y := by
  by_cases he : x = y
  · subst y; exact .refl
  · exact .single ⟨hx, hy, he, hxy⟩

private lemma reach_mono {V : Type*} [DecidableEq V] {K L : FaceSet V} {s t : Finset V} {x y : V}
    (hKL : K ⊆ L) (hst : s ⊆ t)
    (h : Relation.ReflTransGen (Step K s) x y) :
    Relation.ReflTransGen (Step L t) x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ⟨hst he.1, hst he.2.1, he.2.2.1, hKL he.2.2.2⟩

private lemma vertices_nonempty {V : Type*} [Fintype V] {K : FaceSet V} {r : ℕ}
    (hK : IsComplex K) (hp : IsPure K r) (hr : 0 < r) :
    (vertices K).Nonempty := by
  obtain ⟨F, hF⟩ := exists_facet hK hp
  have hc := (facet_iff hp).mp hF |>.2
  obtain ⟨x, hx⟩ := card_pos.mp (hc ▸ hr)
  exact ⟨x, face_vertices hK hF.1 hx⟩

private lemma connected_normal {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    (hK : NormalPseudomanifold K r) (hr : 2 ≤ r) :
    ConnectedOn K (vertices K) := by
  simpa [link_empty] using hK.2.2.2.2 hK.1.1 (by simpa using hr)

private lemma facet_link_iff {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} {s t : Finset V}
    (_hK : IsComplex K) (hp : IsPure K r) (hs : s ∈ K) :
    Facet (link K s) t ↔ Disjoint t s ∧ Facet K (t ∪ s) := by
  rw [facet_iff (link_pure hp hs), facet_iff hp]
  constructor
  · rintro ⟨⟨hd, hf⟩, hc⟩
    refine ⟨hd, hf, ?_⟩
    rw [card_union_of_disjoint hd, hc]
    exact Nat.sub_add_cancel (face_card_le hp hs)
  · rintro ⟨hd, hf, hc⟩
    refine ⟨⟨hd, hf⟩, ?_⟩
    rw [card_union_of_disjoint hd] at hc
    omega

private lemma link_normal_condition {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {s : Finset V} (_hK : IsComplex K) (hp : IsPure K r)
    (hn : ∀ ⦃s⦄, s ∈ K → s.card + 2 ≤ r →
      ConnectedOn (link K s) (vertices (link K s))) (hs : s ∈ K) :
    ∀ ⦃t⦄, t ∈ link K s → t.card + 2 ≤ r - s.card →
      ConnectedOn (link (link K s) t) (vertices (link (link K s) t)) := by
  intro t ht hc
  rw [link_link ht.1]
  apply hn ht.2
  rw [card_union_of_disjoint ht.1]
  have := face_card_le hp hs
  omega

private lemma facet_step_lift {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {F G : Finset V} {x : V} (hK : IsComplex K) (hp : IsPure K r) (hx : {x} ∈ K)
    (h : FacetStep (link K {x}) (r - 1) F G) :
    FacetStep K r (F ∪ {x}) (G ∪ {x}) := by
  have hF := (facet_link_iff hK hp hx).mp h.1
  have hG := (facet_link_iff hK hp hx).mp h.2.1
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
    have := face_card_le hp hx
    simp only [card_singleton] at this
    have := h.2.2.2
    omega

private lemma facet_path_lift {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {F G : Finset V} {x : V} (hK : IsComplex K) (hp : IsPure K r) (hx : {x} ∈ K)
    (h : Relation.ReflTransGen (FacetStep (link K {x}) (r - 1)) F G) :
    Relation.ReflTransGen (FacetStep K r) (F ∪ {x}) (G ∪ {x}) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (facet_step_lift hK hp hx he)

private lemma strong_of_normal {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    (hK : IsComplex K) (hp : IsPure K r)
    (hn : ∀ ⦃s⦄, s ∈ K → s.card + 2 ≤ r →
      ConnectedOn (link K s) (vertices (link K s))) : StronglyConnected K r := by
  induction r using Nat.strong_induction_on generalizing K with
  | ind r ih =>
    refine ⟨exists_facet hK hp, ?_⟩
    intro F G hF hG
    have hcF := (facet_iff hp).mp hF |>.2
    have hcG := (facet_iff hp).mp hG |>.2
    by_cases hr0 : r = 0
    · have hFe : F = ∅ := card_eq_zero.mp (hcF.trans hr0)
      have hGe : G = ∅ := card_eq_zero.mp (hcG.trans hr0)
      rw [hFe, hGe]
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
    have hv : ∀ ⦃v : V⦄ ⦃A B : Finset V⦄, Facet K A → Facet K B →
        v ∈ A → v ∈ B → Relation.ReflTransGen (FacetStep K r) A B := by
      intro v A B hA hB hvA hvB
      have hvK : {v} ∈ K := hK.2 hA.1 (singleton_subset_iff.mpr hvA)
      have hlK := link_complex hK hvK
      have hlp : IsPure (link K {v}) (r - 1) := by simpa using link_pure hp hvK
      have hln := link_normal_condition hK hp hn hvK
      have hls := ih (r - 1) (by omega) hlK hlp (by simpa using hln)
      have hAe : Facet (link K {v}) (A.erase v) := by
        apply (facet_link_iff hK hp hvK).mpr
        refine ⟨by simp, ?_⟩
        simpa [hvA] using hA
      have hBe : Facet (link K {v}) (B.erase v) := by
        apply (facet_link_iff hK hp hvK).mpr
        refine ⟨by simp, ?_⟩
        simpa [hvB] using hB
      have hpath := facet_path_lift hK hp hvK (hls.2 hAe hBe)
      simpa [hvA, hvB] using hpath
    have hconn : ConnectedOn K (vertices K) := by
      simpa [link_empty] using hn hK.1 (by simpa using hr)
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨v, hvG⟩ := card_pos.mp (show 0 < G.card by omega)
    have hpath := hconn.2 (face_vertices hK hF.1 hu) (face_vertices hK hG.1 hvG)
    have htransfer : ∀ ⦃w⦄, Relation.ReflTransGen (Step K (vertices K)) u w →
        ∀ ⦃H⦄, Facet K H → w ∈ H → Relation.ReflTransGen (FacetStep K r) F H := by
      intro w hw
      induction hw with
      | refl => exact fun {H} hH huH => hv hF hH hu huH
      | @tail w q hw he ihw =>
        intro H hH hqH
        obtain ⟨A, hA, heA⟩ := extend_face hp he.2.2.2
        have hwA : w ∈ A := heA (by simp)
        have hqA : q ∈ A := heA (by simp)
        exact (ihw hA hwA).trans (hv hA hH hqA hqH)
    exact htransfer hpath hG hvG

private lemma normal_link {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {s : Finset V} (hK : NormalPseudomanifold K r) (hs : s ∈ K) :
    NormalPseudomanifold (link K s) (r - s.card) := by
  have hlK := link_complex hK.1 hs
  have hlp := link_pure hK.2.1 hs
  have hln := link_normal_condition hK.1 hK.2.1 hK.2.2.2.2 hs
  refine ⟨hlK, hlp, ?_, strong_of_normal hlK hlp hln, hln⟩
  intro t ht hc
  have hsr := face_card_le hK.2.1 hs
  have hc' : (t ∪ s).card + 1 = r := by
    rw [card_union_of_disjoint ht.1]
    omega
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.2.1 ht.2 hc'
  have hat : a ∉ t := fun hv => ha (mem_union_left _ hv)
  have has : a ∉ s := fun hv => ha (mem_union_right _ hv)
  have hbt : b ∉ t := fun hv => hb (mem_union_left _ hv)
  have hbs : b ∉ s := fun hv => hb (mem_union_right _ hv)
  refine ⟨a, b, hab, hat, hbt, ?_⟩
  intro v hvt
  constructor
  · intro hv
    have hvs : v ∉ s := disjoint_left.mp hv.1 (mem_insert_self _ _)
    apply (he v (by simp [hvt, hvs])).mp
    simpa [insert_union] using hv.2
  · intro hv
    have hvs : v ∉ s := by rcases hv with rfl | rfl <;> assumption
    refine ⟨by simpa using And.intro hvs ht.1, ?_⟩
    simpa [insert_union] using (he v (by simp [hvt, hvs])).mpr hv

private lemma rank_vertices_lower {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    (hK : NormalPseudomanifold K r) (hr : 0 < r) :
    r + 1 ≤ (vertices K).card := by
  obtain ⟨F, hF⟩ := exists_facet hK.1 hK.2.1
  have hc := (facet_iff hK.2.1).mp hF |>.2
  obtain ⟨x, hx⟩ := card_pos.mp (hc ▸ hr)
  have heF : F.erase x ∈ K := hK.1.2 hF.1 (erase_subset _ _)
  have hec : (F.erase x).card + 1 = r := by rw [card_erase_of_mem hx]; omega
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.2.1 heF hec
  have hxv := (he x (notMem_erase x F)).mp (by simpa [hx] using hF.1)
  obtain ⟨w, hwx, hw, hwK⟩ : ∃ w, w ≠ x ∧ w ∉ F.erase x ∧ insert w (F.erase x) ∈ K := by
    rcases hxv with rfl | rfl
    · exact ⟨b, hab.symm, hb, (he b hb).mpr (Or.inr rfl)⟩
    · exact ⟨a, hab, ha, (he a ha).mpr (Or.inl rfl)⟩
  have hwF : w ∉ F := fun hwF => hw (mem_erase.mpr ⟨hwx, hwF⟩)
  have hsub : insert w F ⊆ vertices K := by
    apply insert_subset_iff.mpr
    exact ⟨face_vertices hK.1 hwK (mem_insert_self _ _), face_vertices hK.1 hF.1⟩
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hwF, hc] at hh
  exact hh

private lemma skeleton_walk_reach {V : Type*} [DecidableEq V] {K : FaceSet V} {U : Finset V} {a b : V}
    (p : (skeleton K).Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ U) : Relation.ReflTransGen (Step K U) a b := by
  induction p with
  | nil => exact .refl
  | @cons a b c he p ih =>
    exact (Relation.ReflTransGen.single ⟨hp a (by simp), hp b (by simp), he⟩).trans
      (ih (fun v hv => hp v (by simp [hv])))

private lemma rank_two_cycles {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    (hK : NormalPseudomanifold K 2) : (skeleton K).IsCycles := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  have hvK : {v} ∈ K := hK.1.2 hw.2 (by simp)
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.2.1 hvK (by simp)
  apply Set.ncard_eq_two.mpr
  refine ⟨a, b, hab, ?_⟩
  ext u
  simp only [SimpleGraph.mem_neighborSet, skeleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hau : a ≠ v := by simpa using ha
  have hbu : b ≠ v := by simpa using hb
  constructor
  · intro hu
    apply (he u (by simpa using hu.1.symm)).mp
    simpa [pair_comm] using hu.2
  · intro hu
    have huv : u ≠ v := by rcases hu with rfl | rfl <;> assumption
    refine ⟨huv.symm, ?_⟩
    simpa [pair_comm] using (he u (by simpa using huv)).mpr hu

private lemma cycle_two_step_avoid {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {x y z : V} (hK : NormalPseudomanifold K 2)
    (hxy : (skeleton K).Adj x y) (hxz : (skeleton K).Adj x z) :
    Relation.ReflTransGen (Step K ((vertices K).erase x)) y z := by
  by_cases hyz : y = z
  · subst z; exact .refl
  have hc := rank_two_cycles hK
  obtain ⟨p, hp⟩ := (hc.reachable_deleteEdges hxy).exists_isPath
  have he : (skeleton K).deleteEdges {s(x, y)} ≤ skeleton K := SimpleGraph.deleteEdges_le _
  have hleaf : (((skeleton K).deleteEdges {s(x, y)}).neighborSet x).Subsingleton := by
    intro a ha b hb
    have haG := he ha
    have hbG := he hb
    have hay : a ≠ y := by
      intro hay
      subst a
      simp at ha
    have hby : b ≠ y := by
      intro hby
      subst b
      simp at hb
    obtain ⟨u, hu, huniq⟩ := hc.existsUnique_ne_adj hxy
    exact (huniq a ⟨hay.symm, haG⟩).trans (huniq b ⟨hby.symm, hbG⟩).symm
  cases p with
  | nil => exact False.elim (hxy.ne rfl)
  | @cons _ a _ he' p =>
    have haz : a = z := hleaf he' (by
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hxz, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hh
      have : z = y := by
        have := Sym2.eq_iff.mp hh
        rcases this with h | h
        · exact h.2
        · exact False.elim (hxy.ne h.1)
      exact hyz this.symm)
    subst a
    have hxp : x ∉ p.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    let hm := p.map (SimpleGraph.Hom.ofLE he)
    apply reach_symm
    apply skeleton_walk_reach hm
    intro v hv
    have hvp : v ∈ p.support := by simpa [hm] using hv
    have hvx : v ≠ x := by intro h; subst v; exact hxp hvp
    have hwhole : v ∈ (SimpleGraph.Walk.cons he' p).support := by simp [hvp]
    obtain ⟨u, _, hvu⟩ := SimpleGraph.adj_of_mem_walk_support
      (SimpleGraph.Walk.cons he' p) (by simp) hwhole
    have hvK : {v} ∈ K := hK.1.2 (he hvu).2 (by simp)
    exact mem_erase.mpr ⟨hvx, mem_vertices.mpr hvK⟩

private lemma reroute_vertex {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x : V}
    (_hK : IsComplex K) (hc : PreconnectedOn K (vertices K))
    (_hx : x ∈ vertices K)
    (hr : ∀ ⦃a b⦄, Step K (vertices K) x a → Step K (vertices K) x b →
      Relation.ReflTransGen (Step K ((vertices K).erase x)) a b) :
    PreconnectedOn K ((vertices K).erase x) := by
  intro a ha b hb
  have hax : a ≠ x := (mem_erase.mp ha).1
  have hreach := hc (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have hh : ∀ ⦃v⦄, Relation.ReflTransGen (Step K (vertices K)) a v →
      (v ≠ x → Relation.ReflTransGen (Step K ((vertices K).erase x)) a v) ∧
      (v = x → ∃ w, Step K (vertices K) x w ∧
        Relation.ReflTransGen (Step K ((vertices K).erase x)) a w) := by
    intro v hv
    induction hv with
    | refl => exact ⟨fun _ => .refl, fun he => False.elim (hax he)⟩
    | @tail u v hpath he ih =>
      constructor
      · intro hvx
        by_cases hux : u = x
        · obtain ⟨w, hw, haw⟩ := ih.2 hux
          have hxv : Step K (vertices K) x v := hux ▸ he
          exact haw.trans (hr hw hxv)
        · exact (ih.1 hux).tail ⟨mem_erase.mpr ⟨hux, he.1⟩,
            mem_erase.mpr ⟨hvx, he.2.1⟩, he.2.2⟩
      · intro hvx
        have hux : u ≠ x := by intro hux; exact he.2.2.1 (hux.trans hvx.symm)
        exact ⟨u, hvx ▸ step_symm he, ih.1 hux⟩
  exact (hh hreach).1 (mem_erase.mp hb).1

private lemma deletion_nonempty {V : Type*} [DecidableEq V] {U S : Finset V}
    (h : S.card < U.card) : (U \ S).Nonempty := by
  apply sdiff_nonempty.mpr
  intro hsub
  have := card_le_card hsub
  omega

private lemma rank_two_connected {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    (hK : NormalPseudomanifold K 2) : VertexConnected K 2 := by
  have hc := connected_normal hK (by omega)
  have hcard := rank_vertices_lower hK (by omega)
  refine ⟨by omega, ?_⟩
  intro S hS hcS
  have hsmall : S.card ≤ 1 := by omega
  have hn : (vertices K \ S).Nonempty := deletion_nonempty (by omega)
  refine ⟨hn, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSn
  · simpa using hc.2
  have hc1 : S.card = 1 := by have := hSn.card_pos; omega
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc1
  have hx : x ∈ vertices K := hS (by simp)
  have hh := reroute_vertex hK.1 hc.2 hx (fun {a b} ha hb =>
    cycle_two_step_avoid hK ha.2.2 hb.2.2)
  simpa [sdiff_singleton_eq_erase] using hh

end PseudomanifoldProof
