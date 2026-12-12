/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import MathlibExt.Combinatorics.SimpleGraph.Contraction

/-!
# Branch-set models of finite graph minors

A minor step combines or discards branch sets. Conversely, any branch set with more than one
vertex contains an edge that can be contracted. Once the branch sets are singletons, only
vertex and edge deletions are needed.
-/

public section

namespace MetaMathlibExt

open SimpleGraph

universe u
variable {H K G : FinGraph.{u}}

/-- **Branch sets modelling a finite graph.** A family $(B_i)_{i\in V(H)}$ models a finite simple
graph $H$ in a finite simple graph $G$ if its sets are nonempty, induce connected subgraphs of
$G$, and are pairwise disjoint, and each edge $ij$ of $H$ has an edge of $G$ between $B_i$ and
$B_j$. The branch sets need not cover $G$, and $G$ may have edges between sets for nonadjacent
vertices of $H$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §1.7, pp. 19–20.
- S. Norin, *Graph Minor Theory*, lecture notes, McGill University, Winter 2017,
  [§1.1, p. 2](https://www.math.mcgill.ca/snorin/math599w2017/Notes.pdf#page=2),
  for a model of $H$ in $G$ by vertex-disjoint connected subgraphs; the formulation by vertex sets
  inducing connected subgraphs is adopted here. -/
structure FinGraph.IsBranchSetModel (H G : FinGraph) (B : H.V → Set G.V) : Prop where
  connected (i) : (G.G.induce (B i)).Connected
  disjoint : Pairwise fun i j ↦ Disjoint (B i) (B j)
  edge {i j} : H.G.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.G.Adj x y

private theorem same_branch {B : H.V → Set G.V} (h : H.IsBranchSetModel G B)
    {i j x} (hx : x ∈ B i) (hy : x ∈ B j) : i = j :=
  by_contra fun hij ↦ Set.disjoint_left.mp (h.disjoint hij) hx hy

-- Restrict a model to a subgraph by reindexing its branch sets.
private theorem restrict_model {B : K.V → Set G.V} (h : K.IsBranchSetModel G B)
    (f : H.V → K.V) (hf : Function.Injective f) (he : ∀ {i j}, H.G.Adj i j → K.G.Adj (f i) (f j)) :
    H.IsBranchSetModel G (B ∘ f) where
  connected i := h.connected (f i)
  disjoint _ _ hij := h.disjoint (hf.ne hij)
  edge e := h.edge (he e)

private theorem model_of_step {B : K.V → Set G.V} (h : K.IsBranchSetModel G B)
    (s : MinorStep H K) : ∃ C, H.IsBranchSetModel G C := by
  classical
  cases s with
  | iso e => exact ⟨_, restrict_model h e e.injective (fun hij ↦ e.map_adj_iff.mpr hij)⟩
  | deleteVertex f hf _ _ =>
    exact ⟨_, restrict_model h f f.injective (fun hij ↦ (hf _ _).mp hij)⟩
  | deleteEdge e he _ _ _ _ _ => exact ⟨_, restrict_model h e e.injective (he _ _)⟩
  | contractEdge f hsurj a b hab _ hab' hf he =>
    let C (i : H.V) : Set G.V := {x | ∃ j, f j = i ∧ x ∈ B j}
    refine ⟨C, ⟨?_, ?_, ?_⟩⟩
    · intro i
      obtain ⟨j, rfl⟩ := hsurj i
      by_cases hj : f j = f a
      · have hC : C (f j) = B a ∪ B b := by
          ext x
          change (∃ t, f t = f j ∧ x ∈ B t) ↔ x ∈ B a ∨ x ∈ B b
          constructor
          · rintro ⟨t, ht, hx⟩
            rcases hf t a (ht.trans hj) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          · rintro (hx | hx)
            · exact ⟨a, hj.symm, hx⟩
            · exact ⟨b, hab'.symm.trans hj.symm, hx⟩
        rw [hC]
        obtain ⟨x, hx, y, hy, hxy⟩ := h.edge hab
        exact connected_induce_union (h.connected a).preconnected (h.connected b).preconnected
          hx hy hxy
      · have hC : C (f j) = B j := by
          ext x
          refine ⟨?_, fun hx ↦ ⟨j, rfl, hx⟩⟩
          rintro ⟨t, ht, hx⟩
          rcases hf t j ht with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hx
          · exact (hj hab'.symm).elim
          · exact (hj rfl).elim
        rw [hC]
        exact h.connected j
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
      exact hij (congrArg f (same_branch h hs ht))
    · intro i j hij
      obtain ⟨s, t, rfl, rfl, hst⟩ := ((he _ _).mp hij).2
      obtain ⟨x, hx, y, hy, hxy⟩ := h.edge hst
      exact ⟨x, ⟨s, rfl, hx⟩, y, ⟨t, rfl, hy⟩, hxy⟩

private theorem exists_model_of_minor (h : IsMinor H G) : ∃ B, H.IsBranchSetModel G B := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun i ↦ {i}, ⟨fun _ ↦ Connected.of_subsingleton, ?_, ?_⟩⟩
    · exact fun _ _ hij ↦ Set.disjoint_singleton.mpr hij
    · exact fun {i j} hij ↦ ⟨i, rfl, j, rfl, hij⟩
  | head s _ ih => obtain ⟨_, hB⟩ := ih; exact model_of_step hB s

attribute [local instance] FinGraph.fin

-- Delete the edges of a spanning supergraph that are not in the desired graph.
private theorem minor_of_le {V : Type u} [Finite V] (A J : SimpleGraph V) (h : A ≤ J) :
    IsMinor ⟨V, A⟩ ⟨V, J⟩ := by
  classical
  by_cases h' : J ≤ A
  · obtain rfl := le_antisymm h h'
    exact .refl _
  obtain ⟨x, y, hxy, hnot⟩ : ∃ x y, J.Adj x y ∧ ¬A.Adj x y := by
    by_contra! hn
    exact h' (fun u v huv ↦ hn u v huv)
  let L := J.deleteEdges {s(x, y)}
  have hL : A ≤ L := by
    intro i j hij
    refine deleteEdges_adj.mpr ⟨h hij, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hij
    · exact hnot hij.symm
  have hmiss : ¬L.Adj x y := by simp [L]
  have hlt : L.edgeSet.ncard < J.edgeSet.ncard :=
    Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr
      (lt_of_le_of_ne (J.deleteEdges_le _) (by intro h; apply hmiss; rwa [h])))
  refine (minor_of_le A L hL).trans (.of_step (.deleteEdge _ _ (Equiv.refl V)
    (fun _ _ hij ↦ J.deleteEdges_le _ hij) x y hxy hmiss ?_))
  intro i j hij
  by_cases he : s(i, j) = s(x, y)
  · exact .inr (Sym2.eq_iff.mp he)
  · exact .inl (deleteEdges_adj.mpr ⟨hij, he⟩)
termination_by J.edgeSet.ncard
decreasing_by exact hlt

-- First delete vertices outside the image of the injection, then delete excess edges.
private theorem minor_of_injection (H G : FinGraph.{u}) (f : H.V → G.V)
    (hf : Function.Injective f) (he : ∀ {i j}, H.G.Adj i j → G.G.Adj (f i) (f j)) :
    IsMinor H G := by
  classical
  by_cases hs : Function.Surjective f
  · let e := Equiv.ofBijective f ⟨hf, hs⟩
    exact (minor_of_le H.G (G.G.comap e) (fun _ _ hij ↦ he hij)).trans (.of_iso (Iso.comap e G.G))
  obtain ⟨v, hv⟩ : ∃ v, ∀ i, f i ≠ v := by simpa [Function.Surjective] using hs
  let S := {x : G.V | x ≠ v}
  let J : FinGraph := ⟨S, G.G.induce S⟩
  let g (i : H.V) : J.V := ⟨f i, hv i⟩
  have hlt : Nat.card J.V < Nat.card G.V := by
    let _ := Fintype.ofFinite G.V
    change Nat.card S < Nat.card G.V
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := v) (by simp [S])
  refine (minor_of_injection H J g (fun _ _ h ↦ hf (congrArg Subtype.val h))
    (fun hij ↦ he hij)).trans (.of_step (.deleteVertex J G (Function.Embedding.subtype (· ∈ S))
    (fun _ _ ↦ Iff.rfl) v ?_))
  exact fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
termination_by Nat.card G.V

-- An edge that collapses under a vertex map contributes a trivial reachability step.
private theorem connected_induce_image {V W : Type*} {A : SimpleGraph V} {s : Set V}
    (hs : (A.induce s).Connected) (f : V → W) : ((A.map f).induce (f '' s)).Connected := by
  let g := Set.imageFactorization f s
  have : Nonempty (f '' s) := Nonempty.map g hs.nonempty
  refine ⟨?_⟩
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  have h := (reachable_iff_reflTransGen _ _).mp (hs ⟨x, hx⟩ ⟨y, hy⟩)
  apply (reachable_iff_reflTransGen _ _).mpr
  apply h.lift' g
  intro i j hij
  change Relation.ReflTransGen _ (g i) (g j)
  by_cases heq : f i = f j
  · have : g i = g j := Subtype.ext heq
    rw [this]
  · exact Relation.ReflTransGen.single (map_adj_apply' (induce_adj.mp hij) heq)

-- If a contraction identifies vertices only within a single branch, the images still model H.
private theorem model_image {B : H.V → Set G.V} (h : H.IsBranchSetModel G B)
    {W : Type u} [Finite W] (f : G.V → W)
    (hf : ∀ {i j x y}, x ∈ B i → y ∈ B j → f x = f y → i = j) :
    H.IsBranchSetModel ⟨W, G.G.map f⟩ (fun i ↦ f '' B i) where
  connected i := connected_induce_image (h.connected i) f
  disjoint i j hij := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hij (hf hx hy hxy.symm)
  edge {i j} hij := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h.edge hij
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩,
      map_adj_apply' hxy (fun heq ↦ hij.ne (hf hx hy heq))⟩

private theorem minor_of_model {H G : FinGraph.{u}} {B : H.V → Set G.V}
    (h : H.IsBranchSetModel G B) : IsMinor H G := by
  classical
  by_cases hs : ∀ i, (B i).Subsingleton
  · let f (i : H.V) : G.V := (h.connected i).nonempty.some
    have hm (i) : f i ∈ B i := (h.connected i).nonempty.some.property
    apply minor_of_injection H G f (fun i j hij ↦ same_branch h (hm i) (hij ▸ hm j))
    intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := h.edge hij
    rwa [hs i hx (hm i), hs j hy (hm j)] at hxy
  -- Pick an internal edge of a branch with at least two vertices.
  obtain ⟨i, hi⟩ := not_forall.mp hs
  have : Nontrivial (B i) := Set.nontrivial_coe_sort.mpr (Set.not_subsingleton_iff.mp hi)
  let x := (h.connected i).nonempty.some
  obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr
    ((h.connected i).preconnected.not_isIsolated x)
  let a : G.V := x
  let b : G.V := y
  have hab : G.G.Adj a b := hxy
  let D : Set G.V := ({a, b} : Set G.V)ᶜ
  let f := collapseOutside D
  let J : FinGraph.{u} := ⟨Option D, G.G.contractOutside D⟩
  have ha : a ∉ D := by simp [D]
  have hb : b ∉ D := by simp [D]
  have hsurj : Function.Surjective f := collapseOutside_surjective ⟨a, ha⟩
  have hcollapse : f a = f b := by simp [f, ha, hb]
  have hf {z w} (heq : f z = f w) : z = w ∨ z = a ∧ w = b ∨ z = b ∧ w = a := by
    cases hw : f w with
    | some t =>
      exact .inl (((collapseOutside_eq_some_iff D z t).mp (heq.trans hw)).trans
        ((collapseOutside_eq_some_iff D w t).mp hw).symm)
    | none =>
      have hz := (collapseOutside_eq_none_iff D z).mp (heq.trans hw)
      have hw' := (collapseOutside_eq_none_iff D w).mp hw
      simp only [D, Set.notMem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw'
      grind
  have hJ : H.IsBranchSetModel J (fun j ↦ f '' B j) := by
    apply model_image h f
    intro j k z w hz hw heq
    rcases hf heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact same_branch h hz hw
    · exact (same_branch h hz x.property).trans (same_branch h y.property hw)
    · exact (same_branch h hz y.property).trans (same_branch h x.property hw)
  have hstep : MinorStep J G := by
    refine .contractEdge _ _ f hsurj a b hab hab.ne hcollapse (fun _ _ ↦ hf) ?_
    intro z w
    rw [show J.G = G.G.map f from rfl, map_adj']
    grind
  have hlt : Nat.card J.V < Nat.card G.V := by
    let _ := Fintype.ofFinite G.V
    let _ := Fintype.ofFinite J.V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective (show G.V → J.V from f) hsurj
      (fun hinj ↦ hab.ne (hinj hcollapse))
  exact (minor_of_model hJ).trans (.of_step hstep)
termination_by Nat.card G.V
decreasing_by exact hlt

/-- **Finite graph minors are exactly the graphs with branch-set models.** For finite simple
graphs $H$ and $G$, $H$ can be obtained from $G$, up to isomorphism, by vertex deletions, edge
deletions and edge contractions if and only if the vertices of $H$ index disjoint nonempty
connected vertex sets of $G$ with an edge between the corresponding sets for each edge of $H$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §1.7, pp. 19–20, and Corollary 1.7.2, p. 20.
- S. Norin, *Graph Minor Theory*, lecture notes, McGill University, Winter 2017,
  [§1.1, Lemma 1.2, pp. 2–3](https://www.math.mcgill.ca/snorin/math599w2017/Notes.pdf#page=2),
  for models by vertex-disjoint connected subgraphs; the formulation by vertex sets inducing
  connected subgraphs is not stated there and is proved here. -/
theorem isMinor_iff_exists_branchSetModel (H G : FinGraph.{u}) :
    IsMinor H G ↔ ∃ B, H.IsBranchSetModel G B :=
  ⟨exists_model_of_minor, fun ⟨_, h⟩ ↦ minor_of_model h⟩

end MetaMathlibExt
