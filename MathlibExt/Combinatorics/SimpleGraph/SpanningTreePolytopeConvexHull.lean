/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Edmonds' spanning tree polytope theorem

For a finite connected edge-indexed multigraph with at least two vertices, the spanning tree
polytope is the convex hull of the indicator vectors of the spanning trees. It is also the base
polytope of the graphic matroid, whose independent sets are the forests without parallel edges
and whose bases are the spanning trees, and for every cost vector a spanning tree minimizes the
cost both among spanning trees and over the polytope.

The proof follows the greedy argument. If every edge of an edge set `X` joins two vertices of one
component of a forest `I`, then every point of the polytope has weight at most `|I|` on `X`: sum
the polytope constraints over the components of `I`. For a cost vector `c`, a base of the graphic
matroid whose intersection with each sublevel set of `c` is a basis of that set is a spanning
tree, and summation by parts shows that its cost is at most the cost of every point of the
polytope. Strict separation of a point from the convex hull of the finitely many spanning-tree
indicator vectors then gives the reverse inclusion.
-/

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

/-! ### Forests without parallel edges and the graphic matroid -/

/-- No endpoint pair of an edge is a diagonal. -/
private theorem not_isDiag_ends {V E : Type*} (G : EdgeIndexedMultigraph V E) (e : E) :
    ¬(G.ends e).IsDiag := by
  induction h : G.ends e using Sym2.inductionOn with
  | hf u v =>
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    exact G.loopless e u h

/-- The edge set of the simple graph spanned by the endpoint pairs of `F`. -/
private theorem edgeSet_fromEdgeSet_ends {V E : Type*} (G : EdgeIndexedMultigraph V E)
    (F : Set E) : (fromEdgeSet (G.ends '' F)).edgeSet = G.ends '' F := by
  rw [edgeSet_fromEdgeSet]
  ext x
  simp only [Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he, rfl⟩, G.not_isDiag_ends e⟩

/-- Adjacency in the simple graph spanned by the endpoint pairs of `F`. -/
private theorem adj_fromEdgeSet_ends {V E : Type*} (G : EdgeIndexedMultigraph V E)
    (F : Set E) {u v : V} :
    (fromEdgeSet (G.ends '' F)).Adj u v ↔ ∃ e ∈ F, G.ends e = s(u, v) := by
  rw [fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, -⟩
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨⟨e, he, h⟩, ?_⟩
    rintro rfl
    exact G.loopless e u h

/-- The independent sets of the graphic matroid: forests without parallel edges. -/
private def IndepEdges {V E : Type*} (G : EdgeIndexedMultigraph V E) (F : Set E) : Prop :=
  Set.InjOn G.ends F ∧ (fromEdgeSet (G.ends '' F)).IsAcyclic

/-- A forest without parallel edges and with `k` components on `n` vertices has `n - k` edges. -/
private theorem IndepEdges.ncard_add_card {V E : Type*} [Finite V]
    {G : EdgeIndexedMultigraph V E} {F : Set E} (hF : IndepEdges G F) :
    F.ncard + Nat.card (fromEdgeSet (G.ends '' F)).ConnectedComponent = Nat.card V := by
  have h := hF.2.ncard_edgeSet_add_card_connectedComponent
  rwa [G.edgeSet_fromEdgeSet_ends, hF.1.ncard_image] at h

/-- A subset of a forest without parallel edges is one. -/
private theorem IndepEdges.subset {V E : Type*} {G : EdgeIndexedMultigraph V E}
    {I J : Set E} (hJ : IndepEdges G J) (hIJ : I ⊆ J) : IndepEdges G I :=
  ⟨hJ.1.mono hIJ, hJ.2.anti (fromEdgeSet_mono (Set.image_mono hIJ))⟩

/-- The empty edge set is a forest without parallel edges. -/
private theorem indepEdges_empty {V E : Type*} (G : EdgeIndexedMultigraph V E) :
    IndepEdges G ∅ := by
  refine ⟨Set.injOn_empty _, ?_⟩
  rw [Set.image_empty, fromEdgeSet_empty]
  exact isAcyclic_bot

/-- Adding an edge between two components of a forest keeps it a forest without parallel
edges. -/
private theorem IndepEdges.insert_of_not_reachable {V E : Type*}
    {G : EdgeIndexedMultigraph V E} {I : Set E} (hI : IndepEdges G I) {e : E} {u v : V}
    (he : G.ends e = s(u, v)) (huv : ¬(fromEdgeSet (G.ends '' I)).Reachable u v) :
    e ∉ I ∧ IndepEdges G (insert e I) := by
  have hnot : G.ends e ∉ G.ends '' I := by
    rintro ⟨f, hf, hfe⟩
    exact huv ((G.adj_fromEdgeSet_ends I).mpr ⟨f, hf, hfe.trans he⟩).reachable
  have heI : e ∉ I := fun h ↦ hnot ⟨e, h, rfl⟩
  refine ⟨heI, (Set.injOn_insert heI).mpr ⟨hI.1, hnot⟩, ?_⟩
  have hsup : fromEdgeSet (G.ends '' insert e I) = fromEdgeSet (G.ends '' I) ⊔ edge u v := by
    rw [Set.image_insert_eq, he, edge, ← fromEdgeSet_union, Set.union_singleton]
  rw [hsup]
  exact hI.2.sup_edge_of_not_reachable huv

/-- If every adjacent pair of `G₁` is reachable in `G₂`, then so is every pair reachable in
`G₁`. -/
private theorem reachable_of_forall_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v, G₁.Adj u v → G₂.Reachable u v) {u v : V} (huv : G₁.Reachable u v) :
    G₂.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.refl _
  | cons ha _ ih => exact (h _ _ ha).trans ih

/-- If every edge of `G₁` joins two vertices of one component of `G₂`, then `G₂` has at most
as many components as `G₁`. -/
private theorem card_connectedComponent_le {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v, G₁.Adj u v → G₂.Reachable u v) :
    Nat.card G₂.ConnectedComponent ≤ Nat.card G₁.ConnectedComponent := by
  let φ : G₁.ConnectedComponent → G₂.ConnectedComponent :=
    ConnectedComponent.lift (fun v ↦ G₂.connectedComponentMk v)
      (fun _ _ p _ ↦ ConnectedComponent.sound (reachable_of_forall_adj h p.reachable))
  refine Nat.card_le_card_of_surjective φ ?_
  intro c
  induction c using ConnectedComponent.ind with
  | h v => exact ⟨G₁.connectedComponentMk v, rfl⟩

/-- The augmentation property of forests without parallel edges. -/
private theorem IndepEdges.aug {V E : Type*} [Finite V] {G : EdgeIndexedMultigraph V E}
    {I J : Set E} (hI : IndepEdges G I) (hJ : IndepEdges G J) (hIJ : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ IndepEdges G (insert e I) := by
  by_contra hcon
  push Not at hcon
  have hreach : ∀ u v, (fromEdgeSet (G.ends '' J)).Adj u v →
      (fromEdgeSet (G.ends '' I)).Reachable u v := by
    intro u v huv
    obtain ⟨e, heJ, he⟩ := (G.adj_fromEdgeSet_ends J).mp huv
    by_contra hnr
    obtain ⟨heI, hind⟩ := hI.insert_of_not_reachable he hnr
    exact hcon e heJ heI hind
  have h1 := hI.ncard_add_card
  have h2 := hJ.ncard_add_card
  have h3 := card_connectedComponent_le hreach
  omega

/-- The graphic matroid of an edge-indexed multigraph, on all of its edges. -/
private noncomputable def graphicMatroid {V E : Type*} [Finite V] [Finite E]
    (G : EdgeIndexedMultigraph V E) : Matroid E :=
  (IndepMatroid.ofFinite Set.finite_univ (IndepEdges G) G.indepEdges_empty
    (fun _ _ hJ hIJ ↦ hJ.subset hIJ) (fun _ _ hI hJ h ↦ hI.aug hJ h)
    (fun _ _ ↦ Set.subset_univ _)).matroid

private theorem graphicMatroid_indep {V E : Type*} [Finite V] [Finite E]
    (G : EdgeIndexedMultigraph V E) (F : Set E) :
    G.graphicMatroid.Indep F ↔ IndepEdges G F :=
  Iff.rfl

private theorem graphicMatroid_E {V E : Type*} [Finite V] [Finite E]
    (G : EdgeIndexedMultigraph V E) : G.graphicMatroid.E = Set.univ :=
  rfl

/-- A forest without parallel edges on a nonempty vertex set has at most `|V| - 1` edges. -/
private theorem IndepEdges.ncard_le {V E : Type*} [Fintype V] [Nonempty V]
    {G : EdgeIndexedMultigraph V E} {F : Set E} (hF : IndepEdges G F) :
    F.ncard ≤ Fintype.card V - 1 := by
  have h := hF.ncard_add_card
  have hpos : 0 < Nat.card (fromEdgeSet (G.ends '' F)).ConnectedComponent := Nat.card_pos
  rw [← Nat.card_eq_fintype_card]
  omega

/-- The bases of the graphic matroid of a connected multigraph are its spanning trees. -/
private theorem graphicMatroid_isBase_iff {V E : Type*} [Fintype V] [Finite E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected) (T : Set E) :
    G.graphicMatroid.IsBase T ↔ G.IsSpanningTree T := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hB
    have hI : IndepEdges G T := hB.indep
    have hreach : ∀ a b, G.underlying.Adj a b →
        (fromEdgeSet (G.ends '' T)).Reachable a b := by
      intro a b hab
      obtain ⟨e, he⟩ := G.underlying_adj.mp hab
      by_contra hnr
      obtain ⟨heT, hind⟩ := hI.insert_of_not_reachable he hnr
      exact heT (hB.mem_of_insert_indep hind)
    have htree : (fromEdgeSet (G.ends '' T)).IsTree :=
      ⟨⟨fun u v ↦ reachable_of_forall_adj hreach (hconn.preconnected u v)⟩, hI.2⟩
    refine ⟨hI.1, htree, ?_⟩
    have h := htree.ncard_edgeSet_add_one
    rw [G.edgeSet_fromEdgeSet_ends, hI.1.ncard_image, Nat.card_eq_fintype_card] at h
    omega
  · intro hT
    have hI : IndepEdges G T := ⟨hT.1, hT.2.1.isAcyclic⟩
    refine Matroid.Indep.isBase_of_maximal (M := G.graphicMatroid) hI ?_
    intro J hJ hTJ
    refine Set.eq_of_subset_of_ncard_le hTJ ?_
    rw [hT.2.2]
    exact IndepEdges.ncard_le hJ

/-- A forest without parallel edges has at most `|S| - 1` edges inside a nonempty `S`. -/
private theorem IndepEdges.ncard_inter_edgesWithin_le {V E : Type*} [Finite V]
    {G : EdgeIndexedMultigraph V E} {F : Set E} (hF : IndepEdges G F) {S : Set V}
    (hS : S.Nonempty) : (F ∩ G.edgesWithin S).ncard ≤ S.ncard - 1 := by
  have hF' : IndepEdges G (F ∩ G.edgesWithin S) := hF.subset Set.inter_subset_left
  set K := fromEdgeSet (G.ends '' (F ∩ G.edgesWithin S))
  have hiso : ∀ a ∉ S, ∀ b, K.Reachable a b → a = b := by
    intro a ha b hab
    obtain ⟨p⟩ := hab
    cases p with
    | nil => rfl
    | cons h _ =>
      exfalso
      obtain ⟨e, ⟨_, heS⟩, he⟩ := (G.adj_fromEdgeSet_ends _).mp h
      exact ha (heS a (by simp [he]))
  obtain ⟨s₀, hs₀⟩ := hS
  have hinj : Set.InjOn K.connectedComponentMk (insert s₀ Sᶜ) := by
    intro a ha b hb hab
    have hr := ConnectedComponent.exact hab
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · have ha' : a = s₀ := by
          rcases ha with ha | ha
          · exact ha
          · exact absurd haS ha
        have hb' : b = s₀ := by
          rcases hb with hb | hb
          · exact hb
          · exact absurd hbS hb
        rw [ha', hb']
      · exact (hiso b hbS a hr.symm).symm
    · exact hiso a haS b hr
  have hcard : (insert s₀ Sᶜ).ncard ≤ Nat.card K.ConnectedComponent := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_card _
  have h1 : (insert s₀ Sᶜ).ncard = Sᶜ.ncard + 1 :=
    Set.ncard_insert_of_notMem (by simpa using hs₀)
  have h2 := Set.ncard_add_ncard_compl S
  have h3 : (F ∩ G.edgesWithin S).ncard + Nat.card K.ConnectedComponent = Nat.card V :=
    hF'.ncard_add_card
  omega

/-! ### Edge sums and the polytope -/

private theorem edgeSum_univ {E : Type*} [Fintype E] (z : E → ℝ) :
    edgeSum z Set.univ = ∑ e, z e := by
  classical
  simp [edgeSum]

private theorem edgeSum_setOf {E : Type*} [Fintype E] (z : E → ℝ) (p : E → Prop)
    [DecidablePred p] : edgeSum z {e | p e} = ∑ e ∈ Finset.univ.filter p, z e := by
  classical
  unfold edgeSum
  congr 1
  ext e
  simp

private theorem edgeSum_indicator {E : Type*} [Fintype E] (T F : Set E) :
    edgeSum (T.indicator fun _ ↦ (1 : ℝ)) F = ((T ∩ F).ncard : ℝ) := by
  classical
  unfold edgeSum
  rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card']
  congr 2
  ext e
  simp [and_comm]

private theorem edgeSum_eq_sum_mul_indicator {E : Type*} [Fintype E] (c : E → ℝ)
    (T : Set E) : edgeSum c T = ∑ e, c e * T.indicator (fun _ ↦ (1 : ℝ)) e := by
  classical
  unfold edgeSum
  rw [← Finset.sum_subset (Finset.subset_univ T.toFinset)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_toFinset.mp he), mul_one]
  · intro e _ he
    rw [Set.indicator_of_notMem (by simpa using he), mul_zero]

private theorem edgeSum_add_smul {E : Type*} [Fintype E] (a b : ℝ) (x y : E → ℝ)
    (F : Set E) : edgeSum (a • x + b • y) F = a * edgeSum x F + b * edgeSum y F := by
  classical
  simp [edgeSum, Finset.sum_add_distrib, Finset.mul_sum]

/-- The spanning tree polytope is convex. -/
private theorem convex_spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : Convex ℝ G.spanningTreePolytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ ?_, ?_, fun S hS hSV ↦ ?_⟩
  · have h1 := hx.1 e
    have h2 := hy.1 e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · rw [edgeSum_add_smul, hx.2.1, hy.2.1]
    linear_combination (↑(Fintype.card V) - 1 : ℝ) * hab
  · rw [edgeSum_add_smul]
    have h1 := hx.2.2 S hS hSV
    have h2 := hy.2.2 S hS hSV
    nlinarith

/-- The indicator vector of a spanning tree lies in the spanning tree polytope. -/
private theorem indicator_mem_spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hcard : 2 ≤ Fintype.card V) {T : Set E}
    (hT : G.IsSpanningTree T) :
    T.indicator (fun _ ↦ (1 : ℝ)) ∈ G.spanningTreePolytope := by
  refine ⟨fun e ↦ ?_, ?_, fun S hS _ ↦ ?_⟩
  · by_cases he : e ∈ T
    · rw [Set.indicator_of_mem he]
      exact zero_le_one
    · rw [Set.indicator_of_notMem he]
  · rw [edgeSum_indicator, Set.inter_univ, hT.2.2, Nat.cast_sub (by omega), Nat.cast_one]
  · rw [edgeSum_indicator]
    have hI : IndepEdges G T := ⟨hT.1, hT.2.1.isAcyclic⟩
    have h := hI.ncard_inter_edgesWithin_le hS
    have hS1 : 1 ≤ S.ncard := hS.ncard_pos
    rw [← Nat.cast_one, ← Nat.cast_sub hS1]
    exact_mod_cast h

/-- **Rank inequality.** If every edge of `X` joins two vertices of one component of the forest
`I`, then every point of the polytope has weight at most `|I|` on `X`. -/
private theorem edgeSum_le_ncard {V E : Type*} [Fintype V] [Fintype E]
    {G : EdgeIndexedMultigraph V E} {z : E → ℝ} (hz : z ∈ G.spanningTreePolytope)
    {I X : Set E} (hI : IndepEdges G I)
    (hX : ∀ e ∈ X, ∀ u v, G.ends e = s(u, v) → (fromEdgeSet (G.ends '' I)).Reachable u v) :
    edgeSum z X ≤ I.ncard := by
  classical
  set K := fromEdgeSet (G.ends '' I)
  have : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have hcomp : ∀ e ∈ X, ∃ c : K.ConnectedComponent, e ∈ G.edgesWithin c.supp := by
    intro e he
    induction h : G.ends e using Sym2.inductionOn with
    | hf u v =>
      refine ⟨K.connectedComponentMk u, fun w hw ↦ ?_⟩
      rw [inc_iff, h, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (ConnectedComponent.sound (hX e he _ w h)).symm
  have hnn : ∀ e (c : K.ConnectedComponent),
      0 ≤ if e ∈ G.edgesWithin c.supp then z e else 0 := by
    intro e c
    split_ifs
    · exact hz.1 e
    · exact le_rfl
  have step1 : edgeSum z X ≤
      ∑ c : K.ConnectedComponent, edgeSum z (G.edgesWithin c.supp) := by
    unfold edgeSum
    calc ∑ e ∈ X.toFinset, z e
        ≤ ∑ e ∈ X.toFinset, ∑ c : K.ConnectedComponent,
            if e ∈ G.edgesWithin c.supp then z e else 0 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          obtain ⟨c, hc⟩ := hcomp e (Set.mem_toFinset.mp he)
          calc z e = if e ∈ G.edgesWithin c.supp then z e else 0 := by simp [hc]
            _ ≤ _ := Finset.single_le_sum (f := fun c : K.ConnectedComponent ↦
                if e ∈ G.edgesWithin c.supp then z e else 0) (fun c _ ↦ hnn e c)
                (Finset.mem_univ c)
      _ ≤ ∑ e, ∑ c : K.ConnectedComponent,
            if e ∈ G.edgesWithin c.supp then z e else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun e _ _ ↦ Finset.sum_nonneg fun c _ ↦ hnn e c
      _ = ∑ c : K.ConnectedComponent, ∑ e ∈ (G.edgesWithin c.supp).toFinset, z e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp
  have step2 : ∀ c : K.ConnectedComponent,
      edgeSum z (G.edgesWithin c.supp) ≤ (c.supp.ncard : ℝ) - 1 := by
    intro c
    by_cases hc : c.supp = Set.univ
    · have hE : G.edgesWithin c.supp = Set.univ := by
        rw [hc]
        ext e
        simp [edgesWithin]
      rw [hE, hz.2.1, hc, Set.ncard_univ, Nat.card_eq_fintype_card]
    · induction c using ConnectedComponent.ind with
      | h v =>
        exact hz.2.2 _ ⟨v, rfl⟩ (Set.ssubset_univ_iff.mpr hc)
  have step3 : ∑ c : K.ConnectedComponent, ((c.supp.ncard : ℝ) - 1) = I.ncard := by
    have h1 := K.sum_connectedComponent_ncard_supp
    have h2 : I.ncard + Nat.card K.ConnectedComponent = Nat.card V := hI.ncard_add_card
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card (α := K.ConnectedComponent)]
    have : (Nat.card V : ℝ) = I.ncard + Nat.card K.ConnectedComponent := by
      exact_mod_cast h2.symm
    linarith
  calc edgeSum z X ≤ _ := step1
    _ ≤ ∑ c : K.ConnectedComponent, ((c.supp.ncard : ℝ) - 1) :=
        Finset.sum_le_sum fun c _ ↦ step2 c
    _ = I.ncard := step3

/-! ### The greedy bound -/

/-- For every threshold `m` at least every element of `W`, some basis `I` of the sublevel set
`{e | c e ≤ m}` meets the sublevel set at each threshold `w ∈ W` in a basis of that set. -/
private theorem exists_isBasis_chain {E : Type*} (M : Matroid E) (hM : M.E = Set.univ)
    (c : E → ℝ) (W : Finset ℝ) :
    ∀ m : ℝ, (∀ w ∈ W, w ≤ m) → ∃ I, M.IsBasis I {e | c e ≤ m} ∧
      ∀ w ∈ W, M.IsBasis (I ∩ {e | c e ≤ w}) {e | c e ≤ w} := by
  classical
  induction W using Finset.induction_on_max with
  | empty =>
    intro m _
    obtain ⟨I, hI⟩ := M.exists_isBasis {e | c e ≤ m} (by rw [hM]; exact Set.subset_univ _)
    exact ⟨I, hI, by simp⟩
  | insert a W hlt ih =>
    intro m hm
    have ham : a ≤ m := hm a (Finset.mem_insert_self a W)
    obtain ⟨I₀, hI₀, hW⟩ := ih a fun w hw ↦ (hlt w hw).le
    obtain ⟨J, hJ, hJI⟩ := hI₀.exists_isBasis_inter_eq_of_superset
      (show {e | c e ≤ a} ⊆ {e | c e ≤ m} from fun e he ↦ le_trans he ham)
      (by rw [hM]; exact Set.subset_univ _)
    refine ⟨J, hJ, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [hJI]
      exact hI₀
    · have hsub : {e | c e ≤ w} ⊆ {e | c e ≤ a} := fun e he ↦ le_trans he (hlt w hw).le
      have hJw : J ∩ {e | c e ≤ w} = I₀ ∩ {e | c e ≤ w} := by
        rw [← hJI, Set.inter_assoc, Set.inter_eq_right.mpr hsub]
      rw [hJw]
      exact hW w hw

/-- **Summation by parts.** If `d` sums to zero and has nonpositive sums over the sublevel sets
of `c` at the thresholds `W`, and `c` takes values in `W`, then `∑ e, c e * d e` is
nonnegative. -/
private theorem sum_mul_nonneg_of_sublevel {E : Type*} [Fintype E] (d : E → ℝ)
    (hd : ∑ e, d e = 0) (W : Finset ℝ) :
    ∀ c : E → ℝ, (∀ e, c e ∈ W) →
      (∀ w ∈ W, ∑ e ∈ Finset.univ.filter (fun e ↦ c e ≤ w), d e ≤ 0) →
      0 ≤ ∑ e, c e * d e := by
  classical
  induction W using Finset.induction_on_max with
  | empty =>
    intro c hc _
    have : IsEmpty E := ⟨fun e ↦ by simpa using hc e⟩
    simp
  | insert a W hlt ih =>
    intro c hc hD
    rcases W.eq_empty_or_nonempty with rfl | hW
    · have hca : ∀ e, c e = a := fun e ↦ by simpa using hc e
      simp only [hca, ← Finset.mul_sum, hd, mul_zero, le_refl]
    · set b := W.max' hW
      have hbW : b ∈ W := W.max'_mem hW
      have hba : b < a := hlt b hbW
      have hcW : ∀ e, c e ≠ a → c e ∈ W := by
        intro e h
        have := hc e
        rw [Finset.mem_insert] at this
        exact this.resolve_left h
      let c' : E → ℝ := fun e ↦ if c e = a then b else c e
      have hc'W : ∀ e, c' e ∈ W := by
        intro e
        simp only [c']
        split_ifs with h
        · exact hbW
        · exact hcW e h
      have hD' : ∀ w ∈ W, ∑ e ∈ Finset.univ.filter (fun e ↦ c' e ≤ w), d e ≤ 0 := by
        intro w hw
        rcases (W.le_max' w hw).lt_or_eq with hwb | hwb
        · have hfilt : Finset.univ.filter (fun e ↦ c' e ≤ w) =
              Finset.univ.filter (fun e ↦ c e ≤ w) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
            split_ifs with h
            · rw [h]
              constructor <;> intro h' <;> linarith
            · rfl
          rw [hfilt]
          exact hD w (Finset.mem_insert_of_mem hw)
        · have hfilt : Finset.univ.filter (fun e ↦ c' e ≤ w) = Finset.univ := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hwb]
            exact W.le_max' _ (hc'W e)
          rw [hfilt, hd]
      have hmain := ih c' hc'W hD'
      have hsplit : ∑ e, c e * d e = ∑ e, c' e * d e +
          (a - b) * ∑ e ∈ Finset.univ.filter (fun e ↦ c e = a), d e := by
        rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [c']
        split_ifs with h
        · rw [h]
          ring
        · ring
      have htop : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ c e = a), d e := by
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ c e = a) d
        have hfilt : Finset.univ.filter (fun e ↦ ¬c e = a) =
            Finset.univ.filter (fun e ↦ c e ≤ b) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact W.le_max' _ (hcW e h)
          · intro h h'
            rw [h'] at h
            linarith
        have hb' := hD b (Finset.mem_insert_of_mem hbW)
        rw [hfilt] at hpart
        linarith
      rw [hsplit]
      have : 0 ≤ (a - b) * ∑ e ∈ Finset.univ.filter (fun e ↦ c e = a), d e :=
        mul_nonneg (by linarith) htop
      linarith

/-- If `x` and `y` have equal totals and `x` has at most the weight of `y` on each sublevel set
of `c`, then `∑ e, c e * y e ≤ ∑ e, c e * x e`. -/
private theorem sum_mul_le_sum_mul {E : Type*} [Fintype E] (c x y : E → ℝ)
    (hsum : ∑ e, x e = ∑ e, y e)
    (hle : ∀ w ∈ Finset.univ.image c, ∑ e ∈ Finset.univ.filter (fun e ↦ c e ≤ w), x e ≤
      ∑ e ∈ Finset.univ.filter (fun e ↦ c e ≤ w), y e) :
    ∑ e, c e * y e ≤ ∑ e, c e * x e := by
  have h := sum_mul_nonneg_of_sublevel (fun e ↦ x e - y e)
    (by rw [Finset.sum_sub_distrib, hsum, sub_self]) (Finset.univ.image c) c
    (fun e ↦ Finset.mem_image_of_mem c (Finset.mem_univ e))
    (fun w hw ↦ by
      rw [Finset.sum_sub_distrib]
      linarith [hle w hw])
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  linarith

/-- **Greedy lower bound.** For every cost vector there is a spanning tree whose cost is at most
the cost of every point of the polytope. -/
private theorem exists_isSpanningTree_edgeSum_le {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (hcard : 2 ≤ Fintype.card V) (c : E → ℝ) :
    ∃ T, G.IsSpanningTree T ∧
      ∀ z ∈ G.spanningTreePolytope, edgeSum c T ≤ ∑ e, c e * z e := by
  classical
  have hM : G.graphicMatroid.E = Set.univ := G.graphicMatroid_E
  have hm : ∀ e, c e ≤ ∑ e, |c e| := fun e ↦ (le_abs_self _).trans
    (Finset.single_le_sum (fun e _ ↦ abs_nonneg (c e)) (Finset.mem_univ e))
  obtain ⟨B, hB, hchain⟩ := exists_isBasis_chain G.graphicMatroid hM c (Finset.univ.image c)
    (∑ e, |c e|) (fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw
      exact hm e)
  have hBase : G.graphicMatroid.IsBase B := by
    have huniv : {e | c e ≤ ∑ e, |c e|} = Set.univ := Set.eq_univ_of_forall hm
    rw [huniv, ← hM] at hB
    exact Matroid.isBasis_ground_iff.mp hB
  have hT : G.IsSpanningTree B := (G.graphicMatroid_isBase_iff hconn B).mp hBase
  refine ⟨B, hT, fun z hz ↦ ?_⟩
  rw [edgeSum_eq_sum_mul_indicator]
  apply sum_mul_le_sum_mul
  · rw [← edgeSum_univ, hz.2.1, ← edgeSum_univ, edgeSum_indicator, Set.inter_univ, hT.2.2,
      Nat.cast_sub (by omega), Nat.cast_one]
  · intro w hw
    rw [← edgeSum_setOf z (fun e ↦ c e ≤ w),
      ← edgeSum_setOf (B.indicator fun _ ↦ (1 : ℝ)) (fun e ↦ c e ≤ w), edgeSum_indicator]
    have hbasis := hchain w hw
    have hI : IndepEdges G (B ∩ {e | c e ≤ w}) := hbasis.indep
    refine edgeSum_le_ncard hz hI fun e he u v huv ↦ ?_
    by_contra hnr
    obtain ⟨heI, hind⟩ := hI.insert_of_not_reachable huv hnr
    exact heI (hbasis.mem_of_insert_indep he hind)

/-! ### Separation and the theorem -/

/-- **Separation step.** Every point of the polytope lies in the convex hull of the
spanning-tree indicator vectors. -/
private theorem spanningTreePolytope_subset_convexHull {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.spanningTreePolytope ⊆ convexHull ℝ
      ((fun T : Set E ↦ T.indicator (fun _ ↦ (1 : ℝ))) '' {T | G.IsSpanningTree T}) := by
  classical
  intro z hz
  by_contra hzn
  have hfin : ((fun T : Set E ↦ T.indicator (fun _ ↦ (1 : ℝ))) ''
      {T | G.IsSpanningTree T}).Finite := Set.toFinite _
  obtain ⟨f, u, hfz, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) hzn
  let c : E → ℝ := fun i ↦ f fun j ↦ if i = j then 1 else 0
  have hf : ∀ x : E → ℝ, f x = ∑ e, c e * x e := by
    intro x
    rw [show f x = (f : (E → ℝ) →ₗ[ℝ] ℝ) x from rfl, LinearMap.pi_apply_eq_sum_univ]
    simp [c, mul_comm]
  obtain ⟨T, hT, hle⟩ := G.exists_isSpanningTree_edgeSum_le hconn hcard c
  have h1 := hfb _ (subset_convexHull ℝ _ ⟨T, hT, rfl⟩)
  have h2 := hle z hz
  rw [hf] at hfz h1
  rw [edgeSum_eq_sum_mul_indicator] at h2
  linarith

/-- **Edmonds' spanning tree polytope theorem.** For a finite connected loopless
edge-indexed multigraph with at least two vertices, the spanning tree polytope is the
convex hull of its spanning-tree indicator vectors. It is also the base polytope
(the convex hull of base indicators) of the graphic matroid: its independent sets
are forests with no parallel pair, and its bases are precisely the spanning trees.
For every real cost vector, a spanning tree attains the minimum cost both among
spanning trees and over the polytope. Both the vertex and edge types are finite;
parallel edges retain their distinct identities.

Sources:
- [Jack Edmonds, *Matroids and the greedy algorithm*][edmonds1971matroids]
- [Anna R. Karlin, Nathan Klein and Shayan Oveis Gharan, *A (Slightly) Improved Approximation
  Algorithm for Metric TSP* (§2.2, equation (2))][karlin2023slightly] -/
public theorem spanningTreePolytope_eq_convexHull {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (G.spanningTreePolytope = convexHull ℝ
      ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) ''
        {T | G.IsSpanningTree T})) ∧
    (∃ M : Matroid E, M.E = Set.univ ∧
      (∀ F : Set E, M.Indep F ↔
        Set.InjOn G.ends F ∧ (fromEdgeSet (G.ends '' F)).IsAcyclic) ∧
      (∀ T : Set E, M.IsBase T ↔ G.IsSpanningTree T) ∧
      G.spanningTreePolytope = convexHull ℝ
        ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) '' {T | M.IsBase T})) ∧
    ∀ c : E → ℝ, ∃ T : Set E, G.IsSpanningTree T ∧
      IsLeast {a : ℝ | ∃ U : Set E, G.IsSpanningTree U ∧ a = edgeSum c U}
        (edgeSum c T) ∧
      IsLeast {a : ℝ | ∃ z ∈ G.spanningTreePolytope, a = ∑ e, c e * z e}
        (edgeSum c T) := by
  have hPeq : G.spanningTreePolytope = convexHull ℝ
      ((fun T : Set E ↦ T.indicator (fun _ ↦ (1 : ℝ))) '' {T | G.IsSpanningTree T}) := by
    refine Set.Subset.antisymm (G.spanningTreePolytope_subset_convexHull hconn hcard) ?_
    refine convexHull_min ?_ G.convex_spanningTreePolytope
    rintro _ ⟨T, hT, rfl⟩
    exact G.indicator_mem_spanningTreePolytope hcard hT
  refine ⟨hPeq, ⟨G.graphicMatroid, G.graphicMatroid_E, fun F ↦ G.graphicMatroid_indep F,
    G.graphicMatroid_isBase_iff hconn, ?_⟩, fun c ↦ ?_⟩
  · have hbases : {T | G.graphicMatroid.IsBase T} = {T | G.IsSpanningTree T} := by
      ext T
      exact G.graphicMatroid_isBase_iff hconn T
    rw [hbases]
    exact hPeq
  · obtain ⟨T, hT, hle⟩ := G.exists_isSpanningTree_edgeSum_le hconn hcard c
    have hmem := G.indicator_mem_spanningTreePolytope hcard hT
    refine ⟨T, hT, ⟨⟨T, hT, rfl⟩, ?_⟩, ⟨⟨_, hmem, edgeSum_eq_sum_mul_indicator c T⟩, ?_⟩⟩
    · rintro _ ⟨U, hU, rfl⟩
      rw [edgeSum_eq_sum_mul_indicator c U]
      exact hle _ (G.indicator_mem_spanningTreePolytope hcard hU)
    · rintro _ ⟨z, hz, rfl⟩
      exact hle z hz

end SimpleGraph.EdgeIndexedMultigraph
