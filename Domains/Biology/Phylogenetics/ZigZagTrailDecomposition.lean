/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Digraph.ZigZagTrail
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
  /-- There is no directed cycle. -/
  acyclic : G.IsAcyclic
  /-- The root is not a taxon. -/
  root_not_leaf : r ∉ X
  /-- The root has no parent and has one or two children. -/
  root_degree : (G.incoming r).ncard = 0 ∧ (G.outgoing r).ncard ∈ ({1, 2} : Set ℕ)
  /-- Each taxon has one incoming arc and no outgoing arc. -/
  leaf_degree : ∀ v ∈ X, (G.incoming v).ncard = 1 ∧ (G.outgoing v).ncard = 0
  /-- The internal vertices other than the root are tree vertices or reticulations. -/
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

end PhylogeneticNetwork
