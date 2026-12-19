/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Unordered pendant trees of a well-founded multigraph

Unrolling a vertex attaches one subtree per outgoing arc, not one per distinct destination.
Choosing one list representative for each multiset makes unordered tree isomorphism equality
of the recursively constructed shapes. No order on labels or vertices is needed.
-/

@[expose] public section

namespace DAGUnfolding

/-- A finite labelled tree represented by a root label and a list of child trees. Raw values may
order their siblings differently; `unorderedNode` uses a single representative for each multiset.
Sources: Huber, Moulton, Steel and Wu (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
inductive Shape (L : Type*) where
  /-- A root with a label and a finite list of child trees.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  | node (label : L) (branches : List (Shape L))

/-- The label at the root of a finite tree.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
def Shape.rootLabel {L : Type*} : Shape L → L
  | .node l _ => l

/-- The multiset of child trees of a finite tree, including multiplicities.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
def Shape.children {L : Type*} : Shape L → Multiset (Shape L)
  | .node _ cs => cs

/-- Attach the trees of `cs` below a new root labelled `l`, choosing child order from their
multiset alone. Consequently permutations give exactly the same tree, including at internal nodes
when the child trees have themselves been constructed by `unorderedNode`.
Sources: Derived here from labelled tree isomorphism in Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def unorderedNode {L : Type*} (l : L) (cs : Multiset (Shape L)) : Shape L :=
  .node l cs.toList

/-- The child multiset of the unordered node with any label `l` and child multiset `cs` is `cs`.
Sources: Derived here from Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
@[simp] theorem children_unorderedNode {L : Type*} (l : L) (cs : Multiset (Shape L)) :
    (unorderedNode l cs).children = cs := Multiset.coe_toList _

/-- A descendant is a vertex reachable from the root by zero or more child steps, represented
by its pendant tree. Equal pendant trees at different positions represent the same value.
Sources: Huber et al. (2016), §3, quotient by isomorphic pendant trees,
https://doi.org/10.1007/s00285-016-0993-5. -/
def Shape.Below {L : Type*} (r t : Shape L) : Prop :=
  Relation.ReflTransGen (fun a b : Shape L => b ∈ a.children) r t

/-- A child tree of any finite labelled tree has strictly smaller size than its parent.
Sources: Derived here for the finite trees of Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.sizeOf_lt_of_mem_children {L : Type*} [SizeOf L] {t s : Shape L}
    (h : s ∈ t.children) :
    sizeOf s < sizeOf t := by
  cases t with
  | node l cs =>
    have hmem : s ∈ cs := h
    have hlt := List.sizeOf_lt_of_mem hmem
    simp_wf
    omega

/-- A labelled directed multigraph with finitely many outgoing arcs at every vertex and no
infinite descending chain of child steps: the multiplicity of `w` in `next v` counts `v → w`.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5;
well-founded, not necessarily finite, generalization derived here. -/
structure Branching (V L : Type*) where
  /-- Vertex label.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  label : V → L
  /-- The multiset of destinations of all outgoing arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  next : V → Multiset V
  /-- Descending along arcs terminates.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  wf : WellFounded (fun w v => w ∈ next v)

namespace Branching

/-- The rooted tree of paths starting at `v`, labelled at each endpoint, up to unordered
isomorphism: every outgoing arc contributes one recursive child, even for parallel arcs.
Finitely many outgoing arcs and well-founded descent ensure this tree is finite.
Sources: Huber et al. (2016), §3, construction of the path tree,
https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def unfold {V L : Type*} (G : Branching V L) (v : V) : Shape L :=
  G.wf.fix (C := fun _ => Shape L) (fun x rec =>
    unorderedNode (G.label x) ((G.next x).attach.map fun y => rec y.val y.property)) v

/-- At every vertex of a well-founded labelled multigraph with finite branching, the path tree
is obtained by attaching the multiset of path trees at its outgoing arcs below its label.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem unfold_eq {V L : Type*} (G : Branching V L)
    (v : V) : G.unfold v = unorderedNode (G.label v) ((G.next v).map G.unfold) := by
  conv_lhs => unfold unfold; rw [WellFounded.fix_eq]
  exact congrArg _ (Multiset.attach_map_val' _ _)

/-- In a well-founded labelled multigraph of finite out-degree, the child trees at `v` are
exactly the path trees of its outgoing arc destinations, with multiplicity.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem children_unfold {V L : Type*} (G : Branching V L)
    (v : V) : (G.unfold v).children = (G.next v).map G.unfold := by
  rw [G.unfold_eq v, children_unorderedNode]

/-- In a well-founded labelled multigraph of finite out-degree, two path trees agree precisely
when the root labels and the multisets of path trees at outgoing arc destinations agree.
Sources: Derived here from Huber et al. (2016), §§2–3,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem unfold_eq_iff {V L : Type*} (G : Branching V L) (v w : V) : G.unfold v = G.unfold w ↔
    G.label v = G.label w ∧ (G.next v).map G.unfold = (G.next w).map G.unfold := by
  constructor
  · intro h
    refine ⟨?_, (G.children_unfold v).symm.trans ((congrArg Shape.children h).trans
      (G.children_unfold w))⟩
    have e := congrArg Shape.rootLabel h
    rwa [G.unfold_eq v, G.unfold_eq w] at e
  · rintro ⟨hl, hc⟩
    calc G.unfold v = _ := G.unfold_eq v
         _ = unorderedNode (G.label w) ((G.next w).map G.unfold) := by rw [hl, hc]
         _ = G.unfold w := (G.unfold_eq w).symm

/-- The pendant trees occurring in the path tree at `r` are precisely the unfoldings of the
vertices reachable from `r`, including `r`. Outgoing arcs are finite and descent is well founded.
Sources: Huber et al. (2016), §§3–4, root paths and identifiable pairs,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem below_unfold_iff {V L : Type*} (G : Branching V L)
    (r : V) (t : Shape L) : (G.unfold r).Below t ↔
    ∃ v, Relation.ReflTransGen (fun x y => y ∈ G.next x) r v ∧ G.unfold v = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨r, .refl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨u, path, rfl⟩ := ih
      rw [G.children_unfold] at hstep
      obtain ⟨v, hv, he⟩ := Multiset.mem_map.mp hstep
      exact ⟨v, path.tail hv, he⟩
  · rintro ⟨v, path, rfl⟩
    induction path with
    | refl => exact .refl
    | tail _ h ih =>
      exact ih.tail (by rw [G.children_unfold]; exact Multiset.mem_map_of_mem _ h)

/-- Suppose every local collision in a well-founded finitely branching labelled multigraph can
be resolved: vertices with equal path trees and the same set of actual child vertices are equal.
Then the path tree distinguishes all vertices. Child sets in the hypothesis forget multiplicity;
path trees in the conclusion do not. The proof descends to a minimal collision.
Sources: Huber et al. (2016), Theorem 1, (iii) ⇒ (ii), abstract form derived here,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem unfold_injective_of_local {V L : Type*} (G : Branching V L)
    (resolve : ∀ v w, G.unfold v = G.unfold w →
    (∀ x, x ∈ G.next v ↔ x ∈ G.next w) → v = w) : Function.Injective G.unfold := by
  intro v
  induction v using G.wf.induction with
  | h v ih =>
    intro w he
    apply resolve v w he
    have hm := ((G.unfold_eq_iff v w).mp he).2
    intro x
    constructor
    · intro hx
      have hy := Multiset.mem_map_of_mem G.unfold hx
      rw [hm] at hy
      obtain ⟨y, hwy, hxy⟩ := Multiset.mem_map.mp hy
      exact ih x hx hxy.symm ▸ hwy
    · intro hx
      have hy := Multiset.mem_map_of_mem G.unfold hx
      rw [← hm] at hy
      obtain ⟨y, hvy, hyx⟩ := Multiset.mem_map.mp hy
      exact ih y hvy hyx ▸ hvy

end Branching

/-- When `p` is a pendant shape of `r`, every child of `p` is also a pendant shape of `r`.
This multiset of child shapes retains the multiplicity of every outgoing arc.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def Shape.subChildren {L : Type*} (r : Shape L) (p : {s // r.Below s}) :
    Multiset {s // r.Below s} :=
  p.val.children.attach.map fun c => ⟨c.val, p.property.tail c.property⟩

/-- Forgetting the reachability witnesses in the child multiset of any pendant shape `p` of `r`
returns exactly its original child multiset.
Sources: Derived here from Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.subChildren_val {L : Type*} (r : Shape L) (p : {s // r.Below s}) :
    (r.subChildren p).map Subtype.val = p.val.children := by
  simp [Shape.subChildren, Multiset.map_map]

/-- The multigraph of distinct pendant shapes below `r`, with inherited root labels and as many
arcs from `p` to `q` as occurrences of `q` among the immediate children of `p`. When all nodes
use `unorderedNode`, equality of pendant shapes is unordered, label-preserving isomorphism.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def Shape.foldedBranching {L : Type*} (r : Shape L) :
    Branching {s // r.Below s} L where
  label p := p.val.rootLabel
  next := r.subChildren
  wf := by
    apply Subrelation.wf _ (measure (fun p : {s // r.Below s} => sizeOf p.val)).wf
    intro q p h
    apply Shape.sizeOf_lt_of_mem_children
    rw [← r.subChildren_val p]
    exact Multiset.mem_map_of_mem _ h

/-- In a well-founded, finitely branching labelled multigraph, the unfolding of a vertex `r`
cannot equal the unfolding of any proper descendant `a`. The length-zero path permits equality
only at `r` itself.
Sources: Derived here from the root-path construction of Huber et al. (2016), §3,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Branching.eq_of_reachable_unfold_eq {V L : Type*} (G : Branching V L) {r a : V}
    (hr : Relation.ReflTransGen (fun x y => y ∈ G.next x) r a) (he : G.unfold r = G.unfold a) :
    r = a := by
  have step {b c : V} (h : c ∈ G.next b) : sizeOf (G.unfold c) < sizeOf (G.unfold b) := by
    apply Shape.sizeOf_lt_of_mem_children
    rw [G.children_unfold]
    exact Multiset.mem_map_of_mem _ h
  have weak {b c : V} (p : Relation.ReflTransGen (fun x y => y ∈ G.next x) b c) :
      sizeOf (G.unfold c) ≤ sizeOf (G.unfold b) := by
    induction p with
    | refl => exact le_rfl
    | tail _ h ih => exact le_trans (step h).le ih
  obtain h | ⟨b, hb, hba⟩ := hr.cases_head
  · exact h
  · exact ((Nat.ne_of_lt (lt_of_le_of_lt (weak hba) (step hb))) (congrArg sizeOf he.symm)).elim

/-- The labelled, well-founded branching system of finite tree terms: an arc descends to one
immediate subtree, once per occurrence, with inherited root label.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
def Shape.rawTrees (L : Type*) : Branching (Shape L) L where
  label := Shape.rootLabel
  next := Shape.children
  wf := by
    apply Subrelation.wf _ (measure (sizeOf : Shape L → ℕ)).wf
    intro a b h
    exact Shape.sizeOf_lt_of_mem_children h

/-- Normalize an arbitrary list-presented tree by recursively discarding the order, but not the
multiplicity, of every sibling list. Equal unordered subtrees acquire identical representatives.
Sources: Derived here from label-preserving MUL-tree isomorphism in Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def Shape.normalize {L : Type*} (s : Shape L) : Shape L :=
  (Shape.rawTrees L).unfold s

private theorem normalize_eq_iff {L : Type*} (s t : Shape L) : s.normalize = t.normalize ↔
    s.rootLabel = t.rootLabel ∧
    Multiset.Rel (fun a b => Shape.normalize a = Shape.normalize b) s.children t.children := by
  change (Shape.rawTrees L).unfold s = (Shape.rawTrees L).unfold t ↔ _
  rw [(Shape.rawTrees L).unfold_eq_iff, ← Multiset.rel_eq, Multiset.rel_map]
  rfl

/-- Two finite labelled trees are unordered-isomorphic if their roots can be related so that
related vertices have equal labels and their child multisets have a bijective matching by the
same relation. `Multiset.Rel` pairs off individual occurrences, not merely distinct child types.
For finite trees recursive child matchings give an isomorphism of the rooted, labelled trees.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5;
recursive matching formulation derived here. -/
def Shape.Isomorphic {L : Type*} (s t : Shape L) : Prop :=
  ∃ R : Shape L → Shape L → Prop, R s t ∧ ∀ a b, R a b → a.rootLabel = b.rootLabel ∧
    Multiset.Rel R a.children b.children

/-- Two finite labelled trees, with arbitrary list orders on their children, have a label- and
multiplicity-preserving match at every vertex if and only if their unordered normalizations are
equal. This identifies the equivalence relation used in the pendant-type quotient.
Sources: Derived here from Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.isomorphic_iff_normalize_eq {L : Type*} (s t : Shape L) :
    s.Isomorphic t ↔ s.normalize = t.normalize := by
  constructor
  · rintro ⟨R, h, step⟩
    suffices aux : ∀ a b, R a b → Shape.normalize a = Shape.normalize b from aux s t h
    intro a
    induction a using (Shape.rawTrees L).wf.induction with
    | h a ih =>
      intro b hab
      obtain ⟨hlab, hmatch⟩ := step a b hab
      exact (normalize_eq_iff a b).2 ⟨hlab, hmatch.mono fun x hx y _ hxy => ih x hx y hxy⟩
  · intro h
    exact ⟨fun a b => a.normalize = b.normalize, h, fun a b => (normalize_eq_iff a b).1⟩

/-- The path tree of any vertex of a well-founded finitely branching labelled multigraph is
already normalized: every node was built from its multiset of normalized child trees.
Sources: Derived here from the root-path construction of Huber et al. (2016), §3,
https://doi.org/10.1007/s00285-016-0993-5. -/
@[simp] theorem Branching.normalize_unfold {V L : Type*} (G : Branching V L) (v : V) :
    (G.unfold v).normalize = G.unfold v := by
  induction v using G.wf.induction with
  | h v ih =>
    have q := (Shape.rawTrees L).unfold_eq (G.unfold v)
    change (G.unfold v).normalize = unorderedNode (G.unfold v).rootLabel
      ((G.unfold v).children.map Shape.normalize) at q
    have hl : (G.unfold v).rootLabel = G.label v := by rw [G.unfold_eq]; rfl
    rw [hl, G.children_unfold, Multiset.map_map] at q
    exact q.trans ((congrArg (unorderedNode (G.label v))
      (Multiset.map_congr rfl fun a ha => ih a ha)).trans (G.unfold_eq v).symm)

/-- Unfolding the quotient of a finite labelled tree by its pendant shapes recovers the
normalized pendant tree at each quotient vertex. Arc multiplicity is counted even when several
children of one vertex have the same pendant shape.
Sources: Derived here from Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.unfold_foldedBranching {L : Type*} (r : Shape L) (p : {s // r.Below s}) :
    r.foldedBranching.unfold p = p.val.normalize := by
  induction p using r.foldedBranching.wf.induction with
  | h p ih =>
    calc
      r.foldedBranching.unfold p = unorderedNode p.val.rootLabel
          ((r.subChildren p).map r.foldedBranching.unfold) := r.foldedBranching.unfold_eq p
      _ = unorderedNode p.val.rootLabel (p.val.children.map Shape.normalize) := by
        apply congrArg _
        rw [← r.subChildren_val p, Multiset.map_map]
        exact Multiset.map_congr rfl fun q hq => ih q hq
      _ = p.val.normalize := ((Shape.rawTrees L).unfold_eq p.val).symm

/-- For a finite tree `r` the set of its distinct pendant-tree shapes (including `r`) is finite.
Sources: Derived here from finite pendant trees in Huber et al. (2016), §§2–3,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.finite_below {L : Type*} (r : Shape L) : Set.Finite {s | r.Below s} := by
  induction r using (Shape.rawTrees L).wf.induction with
  | h r ih =>
    have h := r.children.finite_toSet.biUnion (t := fun a => {s | a.Below s})
      (fun a ha => ih a ha)
    apply (h.insert r).subset
    intro v hv
    rcases Relation.ReflTransGen.cases_head hv with he | ⟨c, hc, hcv⟩
    · exact Or.inl he.symm
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, hcv⟩)

/-- The pendant-type multigraph is connected from its root, and its root has no parent. This
holds for every finite labelled tree; siblings may be repeated.
Sources: Derived here from Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.rooted_foldedBranching {L : Type*} (r : Shape L) :
    (∀ p : {s // r.Below s}, Relation.ReflTransGen (fun a b => b ∈ r.subChildren a)
      (⟨r, .refl⟩ : {s // r.Below s}) p) ∧
    (∀ p, (⟨r, .refl⟩ : {s // r.Below s}) ∉ r.subChildren p) := by
  have mem (p q : {s // r.Below s}) : q ∈ r.subChildren p ↔ q.val ∈ p.val.children := by
    rw [← r.subChildren_val p, Multiset.mem_map_of_injective Subtype.val_injective]
  constructor
  · rintro ⟨s, hs⟩
    induction hs with
    | refl => exact .refl
    | tail path step ih => exact ih.tail ((mem _ _).2 step)
  · rintro ⟨s, hs⟩ hp
    have lt := Shape.sizeOf_lt_of_mem_children ((mem _ _).1 hp)
    have le : sizeOf s ≤ sizeOf r := by
      clear hp lt
      induction hs with
      | refl => exact le_rfl
      | tail _ h ih => exact le_trans (Shape.sizeOf_lt_of_mem_children h).le ih
    exact (Nat.not_lt_of_ge le) lt

/-- Normalizing a finite ordered tree retains its root label and maps its multiset of children
to their individual normalizations; in particular normalization preserves the out-degree.
Sources: Derived here from labelled tree isomorphism in Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Shape.normalize_node {L : Type*} (s : Shape L) :
    s.normalize = unorderedNode s.rootLabel (s.children.map Shape.normalize) :=
  (Shape.rawTrees L).unfold_eq s

/-- A multigraph on `Fin n` presented by a label and a finite multiset of outgoing destinations
at each vertex, all of them strictly later in the numbering. The reverse index is a descending
rank, so the rows define a well-founded branching system; repeated destinations are allowed.
Sources: Finite DAG topological numbering; derived here for Huber et al. (2016), §3,
https://doi.org/10.1007/s00285-016-0993-5. -/
def Branching.ofForwardRows {n : ℕ} {L : Type*} (label : Fin n → L)
    (rows : Fin n → Multiset (Fin n)) (forward : ∀ p q, q ∈ rows p → p.val < q.val) :
    Branching (Fin n) L where
  label := label
  next := rows
  wf := by
    apply Subrelation.wf _ (measure (fun i : Fin n => n - i.val)).wf
    intro q p h
    have ht := forward p q h
    change n - q.val < n - p.val
    omega

/-- On a finite numbered multigraph every vertex is reachable from `r` if every other vertex
has a parent of strictly smaller index. Paths of length zero are allowed.
Sources: Finite DAG induction, derived here for the rooted networks of Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Branching.reachable_of_numbering {n : ℕ} {L : Type*} (G : Branching (Fin n) L) (r : Fin n)
    (pred : ∀ v, v ≠ r → ∃ u : Fin n, u.val < v.val ∧ v ∈ G.next u) (v : Fin n) :
    Relation.ReflTransGen (fun a b => b ∈ G.next a) r v := by
  induction v using (measure (fun i : Fin n => i.val)).wf.induction with
  | h v ih =>
    by_cases e : v = r
    · subst v; exact .refl
    obtain ⟨u, hu, he⟩ := pred v e
    exact (ih u hu).tail he

end DAGUnfolding
