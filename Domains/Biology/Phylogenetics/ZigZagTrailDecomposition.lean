/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Digraph.ZigZagTrail
public import MathlibExt.Combinatorics.Words.AlternatingTrailLayout
import Mathlib.SetTheory.Cardinal.Finite

/-! # Maximal zig-zag trails and subdivision trees

The root may have one or two children. Arc subsets are distinguished even when the trees they
induce are isomorphic. The arborescence and its leaves are defined independently of any
zig-zag ordering or admissibility conditions.
-/

@[expose] public section

namespace PhylogeneticNetwork

variable {V : Type*} (G : Digraph V)

/-- A simple digraph on finite `V` is a rooted binary phylogenetic network on the leaf set `X`
with root `r` if it is acyclic, `r ∉ X` has degree pair `(0,1)` or `(0,2)`, each leaf has pair
`(1,0)`, and all remaining vertices have pair `(1,2)` or `(2,1)` (indegree first).

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1, https://doi.org/10.1137/19M1297403. -/
structure IsBinaryOn [Finite V] (r : V) (X : Set V) : Prop where
  /-- There is no directed cycle.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1,
https://doi.org/10.1137/19M1297403. -/
  acyclic : G.IsAcyclic
  /-- The root is not a taxon.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1,
https://doi.org/10.1137/19M1297403. -/
  root_not_leaf : r ∉ X
  /-- The root has no parent and has one or two children.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1,
https://doi.org/10.1137/19M1297403. -/
  root_degree : (G.incoming r).ncard = 0 ∧ (G.outgoing r).ncard ∈ ({1, 2} : Set ℕ)
  /-- Each taxon has one incoming arc and no outgoing arc.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1,
https://doi.org/10.1137/19M1297403. -/
  leaf_degree : ∀ v ∈ X, (G.incoming v).ncard = 1 ∧ (G.outgoing v).ncard = 0
  /-- The internal vertices other than the root are tree vertices or reticulations.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.1,
https://doi.org/10.1137/19M1297403. -/
  internal_degree : ∀ v, v ≠ r → v ∉ X →
    ((G.incoming v).ncard = 1 ∧ (G.outgoing v).ncard = 2) ∨
    ((G.incoming v).ncard = 2 ∧ (G.outgoing v).ncard = 1)

private theorem degree_cases [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X) (v : V) :
    ((G.incoming v).ncard ≤ 2 ∧ (G.outgoing v).ncard ≤ 2) ∧
    ((G.incoming v).Nonempty ↔ v ≠ r) ∧ ((G.outgoing v).Nonempty ↔ v ∉ X) := by
  rw [← Set.ncard_pos, ← Set.ncard_pos]
  by_cases hr : v = r
  · subst v
    obtain ⟨hi, ho⟩ := h.root_degree
    have hx := h.root_not_leaf
    rcases ho with ho | ho <;> change _ = _ at ho <;> simp [hi, ho, hx]
  by_cases hx : v ∈ X
  · obtain ⟨hi, ho⟩ := h.leaf_degree v hx
    simp [hi, ho, hx, hr]
  rcases h.internal_degree v hr hx with ⟨hi, ho⟩ | ⟨hi, ho⟩ <;> simp [hi, ho, hx, hr]

/-- Every arc in a finite rooted binary phylogenetic network on `X` with root `r` belongs to
exactly one inclusion-maximal arc set admitting a nonrepeating ordering by shared head or tail.
Thus these sets, not their oriented list representations, give the unique arc decomposition.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.2, https://doi.org/10.1137/19M1297403. -/
theorem existsUnique_maximal_zigZag [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    (e : G.Arc) : ∃! Z : Set G.Arc, Maximal G.zigZagGraph.IsPathSupport Z ∧ e ∈ Z := by
  let C := G.zigZagGraph.connectedComponentMk e
  have hm := G.maximal_zigZag_iff (fun v => (degree_cases G h v).1.1)
    (fun v => (degree_cases G h v).1.2)
  refine ⟨C.supp, ⟨(hm _).mpr ⟨C, rfl⟩, rfl⟩, ?_⟩
  rintro Z ⟨hz, he⟩
  obtain ⟨D, rfl⟩ := (hm Z).mp hz
  exact congrArg SimpleGraph.ConnectedComponent.supp ((D.mem_supp_iff e).mp he).symm

/-- Retaining an arc set `S` of a digraph keeps the whole vertex type; the edge `u → v`
remains precisely when it belongs to `S`.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.2, https://doi.org/10.1137/19M1297403. -/
def retained (S : Set G.Arc) : Digraph V where
  Adj u v := ∃ h : G.Adj u v, (⟨(u, v), h⟩ : G.Arc) ∈ S

/-- A subdivision tree on `X` with root `r`, represented by its arc set `S` in a rooted binary
network, is a spanning arborescence rooted at `r` whose sinks are exactly `X`. Internal
vertices of degree `(1,1)` are allowed: suppressing them gives the binary base tree.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definitions 2.1–2.2, https://doi.org/10.1137/19M1297403. -/
def IsSubdivisionTree (r : V) (X : Set V) (S : Set G.Arc) : Prop :=
  (retained G S).IsRootedTree r ∧ ∀ v, v ∈ X ↔ ∀ w, ¬ (retained G S).Adj v w

/-- At the head of the arc `e` precisely one incoming arc must be retained in `S`, and at
its tail at least one outgoing arc must be retained. At a singleton fiber the arc is forced.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4, https://doi.org/10.1137/19M1297403. -/
def AdmissibleAt (S : Set G.Arc) (e : G.Arc) : Prop :=
  (∃! f : G.Arc, f ∈ S ∧ f.val.2 = e.val.2) ∧ ∃ f : G.Arc, f ∈ S ∧ f.val.1 = e.val.1

private theorem parent_iff (S : Set G.Arc) (v : V) :
    (∃! f : G.Arc, f ∈ S ∧ f.val.2 = v) ↔ ∃! u, (retained G S).Adj u v := by
  constructor
  · rintro ⟨⟨⟨u, w⟩, ha⟩, ⟨hs, rfl⟩, hu⟩
    refine ⟨u, ⟨ha, hs⟩, ?_⟩
    rintro x ⟨h, hm⟩
    exact congrArg (fun f : G.Arc => f.val.1) (hu ⟨(x, w), h⟩ ⟨hm, rfl⟩)
  · rintro ⟨u, ⟨ha, hs⟩, hu⟩
    refine ⟨⟨(u, v), ha⟩, ⟨hs, rfl⟩, ?_⟩
    rintro ⟨⟨x, y⟩, h⟩ ⟨hm, rfl⟩
    exact Subtype.ext (Prod.ext (hu x ⟨h, hm⟩) rfl)

private theorem child_iff (S : Set G.Arc) (v : V) :
    (∃ f : G.Arc, f ∈ S ∧ f.val.1 = v) ↔ ∃ w, (retained G S).Adj v w := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, h⟩, hm, rfl⟩
    exact ⟨y, h, hm⟩
  · rintro ⟨w, h, hm⟩
    exact ⟨⟨(v, w), h⟩, hm, rfl⟩

/-- In a finite rooted binary network on `X` with root `r`, a spanning arc set is a subdivision
tree if and only if every occupied incoming fiber keeps exactly one arc and every occupied
outgoing fiber keeps at least one. Reachability in the retained tree follows from acyclicity.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4 and Theorem 3.1 (Francis–Steel),
https://doi.org/10.1137/19M1297403. -/
theorem subdivisionTree_iff_admissible [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    (S : Set G.Arc) : IsSubdivisionTree G r X S ↔ ∀ e, AdmissibleAt G S e := by
  classical
  let H := retained G S
  have hm : H ≤ G := fun _ _ ⟨ha, _⟩ => ha
  have hi := fun v => (degree_cases G h v).2.1
  have ho := fun v => (degree_cases G h v).2.2
  constructor
  · rintro ⟨ht, hl⟩ e
    have hr := (hi _).mp ⟨e, rfl⟩
    have hx := (ho _).mp ⟨e, rfl⟩
    refine ⟨(parent_iff G S _).mpr (ht.2.2.1 _ hr), (child_iff G S _).mpr ?_⟩
    by_contra! hn
    exact hx ((hl _).mpr hn)
  · intro ha
    have hp (v) (hv : v ≠ r) : ∃! u, H.Adj u v := by
      obtain ⟨e, he⟩ := (hi v).mpr hv
      change e.val.2 = v at he
      exact he ▸ (parent_iff G S _).mp (ha e).1
    have hc (v) (hv : v ∉ X) : ∃ w, H.Adj v w := by
      obtain ⟨e, he⟩ := (ho v).mpr hv
      change e.val.1 = v at he
      exact he ▸ (child_iff G S _).mp (ha e).2
    refine ⟨⟨Digraph.isAcyclic_of_le (@hm) h.acyclic, ?_, hp, ?_⟩, ?_⟩
    · intro u hu
      exact ((hi r).mp ⟨⟨(u, r), hm hu⟩, rfl⟩) rfl
    · intro v
      induction v using (Digraph.isAcyclic_iff_wellFounded.mp h.acyclic).induction with
      | h v ih =>
        by_cases hr : v = r
        · subst v
          exact .refl
        obtain ⟨u, hu, _⟩ := hp v hr
        exact (ih u (hm hu)).tail hu
    · intro v
      refine ⟨fun hv w hw => ((ho v).mp ⟨⟨(v, w), hm hw⟩, rfl⟩) hv, ?_⟩
      intro hn
      by_contra hx
      obtain ⟨w, hw⟩ := hc v hx
      exact hn w hw

private theorem same_component {e f : G.Arc} (h : f.val.1 = e.val.1 ∨ f.val.2 = e.val.2) :
    G.zigZagGraph.connectedComponentMk f = G.zigZagGraph.connectedComponentMk e := by
  by_cases he : f = e
  · rw [he]
  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := G.zigZagGraph) ⟨he, h⟩

/-- Two arc sets agreeing throughout the zig-zag component of `e` satisfy the same
admissibility constraints at `e`: both endpoint fibers lie entirely in that component.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Lemma 4.3, https://doi.org/10.1137/19M1297403. -/
theorem local_congr {S T : Set G.Arc} {e : G.Arc}
    (h : ∀ f, G.zigZagGraph.connectedComponentMk f = G.zigZagGraph.connectedComponentMk e →
      (f ∈ S ↔ f ∈ T)) : AdmissibleAt G S e ↔ AdmissibleAt G T e := by
  have hin (f : G.Arc) : (f ∈ S ∧ f.val.2 = e.val.2) ↔ (f ∈ T ∧ f.val.2 = e.val.2) :=
    and_congr_left fun he => h f (same_component G (.inr he))
  have hout (f : G.Arc) : (f ∈ S ∧ f.val.1 = e.val.1) ↔ (f ∈ T ∧ f.val.1 = e.val.1) :=
    and_congr_left fun he => h f (same_component G (.inl he))
  simp only [AdmissibleAt, hin, hout]

/-- For a zig-zag component `C` of a digraph, its choices are subsets of its arcs that keep
exactly one incoming arc at each represented head and at least one outgoing arc at each
represented tail. The constraints concern only arcs in the component.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Lemma 4.3, https://doi.org/10.1137/19M1297403. -/
abbrev LocalChoice (C : G.zigZagGraph.ConnectedComponent) :=
  {T : Set G.Arc // T ⊆ C.supp ∧ ∀ e ∈ C.supp, AdmissibleAt G T e}

/-- In a finite rooted binary phylogenetic network on `X` rooted at `r`, restriction to the
maximal zig-zag components gives a bijection from the arc sets of subdivision trees to the
product of the locally admissible subsets. Its inverse takes the union of the local choices.
The equivalence allows empty factors, so it also applies when the network is not tree-based.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Lemma 4.3 and Theorem 4.8 (factorization),
https://doi.org/10.1137/19M1297403. -/
def subdivisionTreeEquiv [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X) :
    {S : Set G.Arc // IsSubdivisionTree G r X S} ≃ (∀ C, LocalChoice G C) where
  toFun S C := ⟨S.val ∩ C.supp, Set.inter_subset_right, fun e he =>
    (local_congr G (S := S.val) (T := S.val ∩ C.supp) (e := e) fun f hf =>
      ⟨fun hS => ⟨hS, hf.trans he⟩, And.left⟩).mp ((subdivisionTree_iff_admissible G h _).mp S.2 e)⟩
  invFun F := ⟨{e | e ∈ (F (G.zigZagGraph.connectedComponentMk e)).val},
    (subdivisionTree_iff_admissible G h _).mpr fun e =>
      (local_congr G (S := (F (G.zigZagGraph.connectedComponentMk e)).val)
        (T := {f | f ∈ (F (G.zigZagGraph.connectedComponentMk f)).val}) (e := e) fun f hf => by
          change f ∈ (F (G.zigZagGraph.connectedComponentMk e)).1 ↔
            f ∈ (F (G.zigZagGraph.connectedComponentMk f)).1
          rw [hf]).mp ((F _).2.2 e rfl)⟩
  left_inv S := Subtype.ext <| Set.ext fun _ => ⟨And.left, fun hs => ⟨hs, rfl⟩⟩
  right_inv F := by
    funext C
    apply Subtype.ext
    ext e
    change (e ∈ (F _).1 ∧ e ∈ C.supp) ↔ e ∈ (F C).1
    constructor
    · rintro ⟨he, hc⟩
      rwa [(C.mem_supp_iff e).mp hc] at he
    · intro he
      have hc := (F C).2.1 he
      refine ⟨?_, hc⟩
      rw [(C.mem_supp_iff e).mp hc]
      exact he

/-- In a finite rooted binary network on `X` with root `r`, the number of distinct spanning
subdivision-tree arc sets equals the product of the numbers of locally admissible arc sets
on its maximal zig-zag components. Counts are of embedded trees, not isomorphism classes.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Corollary 5.7 (product),
https://doi.org/10.1137/19M1297403. -/
theorem card_subdivisionTrees [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    [Fintype G.zigZagGraph.ConnectedComponent] :
    Nat.card {S : Set G.Arc // IsSubdivisionTree G r X S} =
      ∏ C : G.zigZagGraph.ConnectedComponent, Nat.card (LocalChoice G C) :=
  (Nat.card_congr (subdivisionTreeEquiv G h)).trans Nat.card_pi

open AlternatingSelections

/-- The blocks of `bs`, regarded as sets, are exactly the full fibers of `key` meeting `C`.
Thus the ordering specifies incidences, without assuming anything about a selected arc set.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def RecordsFibers {E W : Type*} (C : Set E) (key : E → W) (bs : List (List E)) : Prop :=
  (fun B : List E => {f | f ∈ B}) '' {B | B ∈ bs} = (fun e => {f | key f = key e}) '' C

/-- An ordering of an actual zig-zag component `C` has no repeated arcs, lists exactly `C`,
and records exactly the equal-head and equal-tail fibers of the ambient digraph in the
corresponding blocks of its layout. These conditions refer only to arcs and endpoints.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1 and §4.3, https://doi.org/10.1137/19M1297403. -/
structure TrailOrder (C : G.zigZagGraph.ConnectedComponent) where
  /-- The arc order, including its fence endpoints or its cyclic cut.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1 and §4.3,
https://doi.org/10.1137/19M1297403. -/
  layout : Layout G.Arc
  /-- Arcs are not repeated, even when vertices of the network are repeated.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, definition of a zig-zag trail,
https://doi.org/10.1137/19M1297403. -/
  distinct : layout.arcs.Nodup
  /-- All and only the arcs in this component appear.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.2,
https://doi.org/10.1137/19M1297403. -/
  covers : ∀ e, e ∈ layout.arcs ↔ e ∈ C.supp
  /-- The head blocks are the full incoming fibers.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4 and Lemma 4.3,
https://doi.org/10.1137/19M1297403. -/
  heads : RecordsFibers C.supp (fun e : G.Arc => e.val.2) layout.heads
  /-- The tail blocks are the full outgoing fibers.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4 and Lemma 4.3,
https://doi.org/10.1137/19M1297403. -/
  tails : RecordsFibers C.supp (fun e : G.Arc => e.val.1) layout.tails

private theorem records_all {E W : Type*} {C : Set E} {key : E → W} {bs : List (List E)}
    (h : RecordsFibers C key bs) (P : Set E → Prop) :
    (∀ B ∈ bs, P {f | f ∈ B}) ↔ ∀ e ∈ C, P {f | key f = key e} := by
  change _ = _ at h
  simpa only [Set.forall_mem_image, Set.mem_ofPred_eq] using
    (show (∀ A ∈ (fun B : List E => {f | f ∈ B}) '' {B | B ∈ bs}, P A) ↔
      ∀ A ∈ (fun e => {f | key f = key e}) '' C, P A from h ▸ Iff.rfl)

/-- In a component ordered by its actual incidence fibers, the membership word of any arc set
with decidable membership is accepted exactly when each arc in the component satisfies the
incoming and outgoing requirements. The arc set need not be confined to the component.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4 and Theorem 4.8,
https://doi.org/10.1137/19M1297403. -/
theorem TrailOrder.accepts_iff_admissible {C : G.zigZagGraph.ConnectedComponent}
    (o : TrailOrder G C)
    (S : Set G.Arc) [DecidablePred (· ∈ S)] :
    o.layout.shape.Accepts (o.layout.arcs.map (fun e => decide (e ∈ S))) ↔
      ∀ e ∈ C.supp, AdmissibleAt G S e := by
  classical
  let f : G.Arc → Bool := fun e => decide (e ∈ S)
  have hd : o.layout.heads.flatten.Nodup := o.layout.flatten_heads.symm ▸ o.distinct
  have hh (B) (hB : B ∈ o.layout.heads) : (B.filter f).length = 1 ↔ ∃! e, e ∈ B ∧ e ∈ S := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_flatten.mp hd).1 B hB |>.filter f),
      Finset.card_eq_one_iff_existsUnique]
    simp [f]
  change o.layout.shape.Accepts (o.layout.arcs.map f) ↔ _
  rw [Layout.accepts_map_iff]
  have hi := records_all o.heads (fun A => ∃! e, e ∈ A ∧ e ∈ S)
  have ho := records_all o.tails (fun A => ∃ e ∈ A, e ∈ S)
  simp only [Set.mem_ofPred_eq] at hi ho
  constructor
  · rintro ⟨ih, oh⟩
    have i := hi.mp (fun B hB => (hh B hB).mp (ih B hB))
    have t := ho.mp (fun B hB => by simpa [f] using oh B hB)
    intro e he
    simpa only [AdmissibleAt, and_comm] using And.intro (i e he) (t e he)
  · intro h
    have i := hi.mpr (fun e he => by simpa only [and_comm] using (h e he).1)
    have t := ho.mpr (fun e he => by simpa only [and_comm] using (h e he).2)
    exact ⟨fun B hB => (hh B hB).mpr (i B hB), fun B hB => by simpa [f] using t B hB⟩

private theorem prescribe {E : Type*} (l : List E) (hl : l.Nodup) (w : List Bool)
    (hw : w.length = l.length) : ∃ f : E → Bool, l.map f = w := by
  classical
  induction l generalizing w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hw
    exact ⟨fun _ => false, rfl⟩
  | cons x l ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
      obtain ⟨f, hf⟩ := ih ht w (by simpa using hw)
      refine ⟨fun y => if y = x then b else f y, ?_⟩
      simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
      rw [← hf]
      apply List.map_congr_left
      intro y hy
      have hne : y ≠ x := fun he => hn (he ▸ hy)
      simp [hne]

/-- Read a locally admissible arc set in an ordering recording the actual head and tail fibers
of its component, writing a one if and only if the arc is present.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
noncomputable def TrailOrder.encode {C : G.zigZagGraph.ConnectedComponent} (o : TrailOrder G C)
    (S : LocalChoice G C) : {w // o.layout.shape.Accepts w} := by
  classical
  exact ⟨_, (o.accepts_iff_admissible G S.1).mpr S.2.2⟩

/-- An ordering recording the actual head and tail fibers of a component encodes its admissible
subsets bijectively: every shape word specifies exactly one subset of that component.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.8, https://doi.org/10.1137/19M1297403. -/
theorem TrailOrder.bijective_encode {C : G.zigZagGraph.ConnectedComponent} (o : TrailOrder G C) :
    Function.Bijective (o.encode G) := by
  classical
  constructor
  · intro S T he
    have hm : o.layout.arcs.map (fun e => decide (e ∈ S.val)) =
        o.layout.arcs.map (fun e => decide (e ∈ T.val)) := congrArg Subtype.val he
    apply Subtype.ext
    ext e
    by_cases hc : e ∈ C.supp
    · have hbits := List.map_inj_left.mp hm e ((o.covers e).mpr hc)
      simpa using Bool.eq_iff_iff.mp hbits
    · exact iff_of_false (fun h => hc (S.2.1 h)) (fun h => hc (T.2.1 h))
  · rintro ⟨w, hw⟩
    obtain ⟨g, hg⟩ := prescribe o.layout.arcs o.distinct w (o.layout.length_of_accepts hw)
    let S : Set G.Arc := {e | e ∈ C.supp ∧ g e = true}
    let _ : DecidablePred (· ∈ S) := fun _ => Classical.propDecidable _
    have hs : o.layout.arcs.map (fun e => decide (e ∈ S)) = w := by
      rw [← hg]
      apply List.map_congr_left
      intro e he
      have hc : G.zigZagGraph.connectedComponentMk e = C := (o.covers e).mp he
      simp [S, hc]
    refine ⟨⟨S, fun _ he => he.1, (o.accepts_iff_admissible G S).mp (hs ▸ hw)⟩, Subtype.ext hs⟩

/-- Given an ordered maximal component whose head and tail blocks are its actual incidence
fibers, mapping membership over the arc order bijects its locally admissible subsets with
all and only the accepted words of the geometric shape.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equation (1) and Theorem 4.8,
https://arxiv.org/abs/1811.05849v4. -/
noncomputable def TrailOrder.wordEquiv {C : G.zigZagGraph.ConnectedComponent}
    (o : TrailOrder G C) : LocalChoice G C ≃ {w // o.layout.shape.Accepts w} :=
  Equiv.ofBijective (o.encode G) (o.bijective_encode G)

/-- For a finite binary network rooted at `r` on `X`, order each maximal component by a trail
layout recording its actual heads and tails. Reading the indicator of a subdivision tree in
these orders is a bijection onto the product of the shape-specific admissible words, including
the empty factor for a W-fence.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equations (1)–(2),
Theorem 4.8,
https://arxiv.org/abs/1811.05849v4. -/
noncomputable def subdivisionTreeWordEquiv [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    (o : ∀ C, TrailOrder G C) : {S : Set G.Arc // IsSubdivisionTree G r X S} ≃
    (∀ C, {w // (o C).layout.shape.Accepts w}) :=
  (subdivisionTreeEquiv G h).trans (Equiv.piCongrRight fun C => (o C).wordEquiv G)

/-- For a finite binary network rooted at `r` on `X`, with its maximal components listed in
orders recording their incidence fibers, a subdivision tree exists precisely when none of
these components is a W-fence.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Corollary 4.6, https://doi.org/10.1137/19M1297403. -/
theorem treeBased_iff_no_wFence [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    (o : ∀ C, TrailOrder G C) :
    (∃ S, IsSubdivisionTree G r X S) ↔ ∀ C k, (o C).layout.shape ≠ .wFence k := by
  classical
  have shapeOk (s : Shape) : (∃ w, s.Accepts w) ↔ ∀ k, s ≠ .wFence k := by
    simp_rw [Shape.accepts_iff]
    cases s with
    | nFence k => exact ⟨fun _ _ => by simp, fun _ => ⟨_, (), rfl⟩⟩
    | mFence k => exact ⟨fun _ _ => by simp, fun _ => ⟨_, (0 : Fin (k + 1)), rfl⟩⟩
    | crown k => exact ⟨fun _ _ => by simp, fun _ => ⟨_, false, rfl⟩⟩
    | wFence k =>
      constructor
      · rintro ⟨_, i, _⟩
        exact nomatch i
      · intro hn
        exact False.elim (hn k rfl)
  constructor
  · rintro ⟨S, hS⟩ C
    exact (shapeOk _).mp ⟨_, ((subdivisionTreeWordEquiv G h o ⟨S, hS⟩) C).2⟩
  · intro hn
    choose w hw using fun C => (shapeOk _).mpr (hn C)
    exact ⟨_, ((subdivisionTreeWordEquiv G h o).symm fun C => ⟨w C, hw C⟩).2⟩

/-- For a finite rooted binary network on `X` with root `r`, list each maximal component in an
order recording its actual incidence fibers. The number of subdivision trees is the product
of `2` on crowns, `1` on N-fences, `0` on W-fences, and `k+1` on M-fences of `2(k+1)` arcs.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, Corollary 5.7, equation (3),
https://arxiv.org/abs/1811.05849v4. -/
theorem card_subdivisionTrees_of_orders [Finite V] {r : V} {X : Set V} (h : IsBinaryOn G r X)
    [Fintype G.zigZagGraph.ConnectedComponent] (o : ∀ C, TrailOrder G C) :
    Nat.card {S : Set G.Arc // IsSubdivisionTree G r X S} =
      ∏ C, match (o C).layout.shape with
        | .crown _ => 2 | .nFence _ => 1 | .mFence k => k + 1 | .wFence _ => 0 := by
  rw [Nat.card_congr (subdivisionTreeWordEquiv G h o), Nat.card_pi]
  exact Finset.prod_congr rfl fun C _ => (o C).layout.shape.card_words

end PhylogeneticNetwork
