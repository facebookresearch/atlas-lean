/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.Phylogenetics.NormalNetworkCount.MarkedTree
public import Mathlib.Tactic.DeriveFintype

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction

/-!
# Normal networks as decorated block tuples

Choose, for each of the `k` reticulations of a tree-child network, an index in `Fin k` and one
of its two parents as its tree parent `pᵢ`; the other parent is its pointer parent `gᵢ`.
Deleting the edges into the reticulations cuts the network into `k + 1` blocks: the root
block and, for each reticulation `rᵢ`, the block below it. Each block is a vertex-labelled
Motzkin tree whose unary vertices are the tree parents (`attach i`, whose second child is `rᵢ`)
and the pointer parents (`green i`, whose second child is `rᵢ`) placed in it.

A decorated tuple records the blocks and the reticulation labels; `Decorated.digraph`
reassembles the network. Which block contains each mark is a map
`D : NetMark k → Option (Fin k)`; the network is acyclic exactly when the block graph of `D`
is, and then it is normal exactly when every block avoids the relation `forbidden D`.

## Main definitions

* `NetMark`, `MarkedTree.edges`, `MarkedTree.markedVertices`;
* `Decorated`, with `Decorated.blockList`, `Decorated.allLabels`, `Decorated.allMarks`,
  `Decorated.WF`, `Decorated.Adj`, `Decorated.digraph`, `Decorated.rootLabel` and
  `Decorated.PlacedBy`;
* `blockArc`, `BlockAcyclic`, `forbidden` and `placedIn`.

## Main results

* `Decorated.exists_placedBy` and `Decorated.normal_iff`: normality of the reassembled network in
  terms of the placement;
* `card_decorated_normal_eq_sum`: the normal tuples split by their placement;
* `egf_placedBy`: for a fixed placement, the tuples are a labelled product.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

-- The marks: the pointer parent (`green i`) and the tree parent (`attach i`) of the `i`-th
-- reticulation.
inductive NetMark (k : ℕ) : Type where
  | green (i : Fin k)
  | attach (i : Fin k)
  deriving DecidableEq, Fintype

namespace MarkedTree

variable {μ : Type}

-- The parent-child pairs of the tree.
def edges : MarkedTree μ → List (ℕ × ℕ)
  | leaf _ => []
  | node v l r => (v, l.root) :: (v, r.root) :: (l.edges ++ r.edges)
  | mark _ v c => (v, c.root) :: c.edges

-- The marked vertices with their marks.
def markedVertices : MarkedTree μ → List (μ × ℕ)
  | leaf _ => []
  | node _ l r => l.markedVertices ++ r.markedVertices
  | mark m v c => (m, v) :: c.markedVertices

end MarkedTree

-- The blocks (`none` is the root block, `some i` the block below the `i`-th reticulation) and
-- the labels of the reticulations.
structure Decorated (k : ℕ) where
  block : Option (Fin k) → MarkedTree (NetMark k)
  red : Fin k → ℕ

namespace Decorated

variable {k : ℕ} (d : Decorated k)

-- The block indices in a fixed order.
def blockList (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some

-- All vertex labels.
def allLabels : List ℕ :=
  (blockList k).flatMap (fun b => (d.block b).labels) ++ (List.finRange k).map d.red

-- All marks.
def allMarks : List (NetMark k) := (blockList k).flatMap fun b => (d.block b).marks

-- Well formed on the labels `0, …, n - 1`: every label and every mark is used exactly once, and
-- every block is canonical.
def WF (n : ℕ) : Prop :=
  d.allLabels.Nodup ∧ d.allLabels.toFinset = Finset.range n ∧ d.allMarks.Nodup ∧
    (∀ x, x ∈ d.allMarks) ∧ ∀ b, (d.block b).Canonical

-- The edges of the reassembled network: the tree edges of the blocks, the edges from the
-- marked vertices to their reticulations, and the edge from each reticulation to the root of
-- its block.
def Adj (x y : ℕ) : Prop :=
  (∃ b, (x, y) ∈ (d.block b).edges) ∨
    (∃ b i, ((NetMark.green i, x) ∈ (d.block b).markedVertices ∨
        (NetMark.attach i, x) ∈ (d.block b).markedVertices) ∧ y = d.red i) ∨
    ∃ i, x = d.red i ∧ y = (d.block (some i)).root

-- The reassembled network on `Fin n`.
def digraph (n : ℕ) : Digraph (Fin n) where
  Adj x y := d.Adj x.1 y.1

-- The label of the root.
def rootLabel : ℕ := (d.block none).root

-- `D` says which block contains each mark.
def PlacedBy (D : NetMark k → Option (Fin k)) : Prop :=
  ∀ b x, x ∈ (d.block b).marks ↔ D x = b

end Decorated

-- The block graph of a placement: an arc from the block of `attach i` and from the block of
-- `green i` to the block below the `i`-th reticulation.
def blockArc {k : ℕ} (D : NetMark k → Option (Fin k)) (b c : Option (Fin k)) : Prop :=
  ∃ i, c = some i ∧ (D (NetMark.attach i) = b ∨ D (NetMark.green i) = b)

-- The block graph has no cycle.
def BlockAcyclic {k : ℕ} (D : NetMark k → Option (Fin k)) : Prop :=
  ∀ b, ¬ Relation.TransGen (blockArc D) b b

-- The forbidden ancestor pairs inside a block: a tree parent must not lie above its pointer
-- parent, nor above a mark of index `j` whose reticulation block reaches the block of its
-- pointer parent; symmetrically for a pointer parent.
def forbidden {k : ℕ} (D : NetMark k → Option (Fin k)) : NetMark k → NetMark k → Prop
  | NetMark.attach i, y => y = NetMark.green i ∨
      ∃ j, j ≠ i ∧ (y = NetMark.attach j ∨ y = NetMark.green j) ∧
        Relation.ReflTransGen (blockArc D) (some j) (D (NetMark.green i))
  | NetMark.green i, y => y = NetMark.attach i ∨
      ∃ j, j ≠ i ∧ (y = NetMark.attach j ∨ y = NetMark.green j) ∧
        Relation.ReflTransGen (blockArc D) (some j) (D (NetMark.attach i))

-- The marks placed in block `b`.
def placedIn {k : ℕ} (D : NetMark k → Option (Fin k)) (b : Option (Fin k)) :
    Finset (NetMark k) :=
  Finset.univ.filter fun x => D x = b


/-! ### Subtrees of a marked tree -/

namespace MarkedTree

variable {μ : Type}

-- The subtrees, in preorder.
private def subtrees : MarkedTree μ → List (MarkedTree μ)
  | leaf v => [leaf v]
  | node v l r => node v l r :: (l.subtrees ++ r.subtrees)
  | mark m v c => mark m v c :: c.subtrees

-- The immediate subtrees.
private def children : MarkedTree μ → List (MarkedTree μ)
  | leaf _ => []
  | node _ l r => [l, r]
  | mark _ _ c => [c]

private theorem mem_subtrees_self (t : MarkedTree μ) : t ∈ t.subtrees := by
  cases t <;> simp [subtrees]

private theorem mem_subtrees_trans {s t u : MarkedTree μ} (h : s ∈ t.subtrees)
    (hu : u ∈ s.subtrees) : u ∈ t.subtrees := by
  induction t with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at h
    subst h; exact hu
  | node v l r ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simpa [subtrees] using hu
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))
  | mark m v c ih =>
    simp only [subtrees, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [subtrees] using hu
    · exact Or.inr (ih h)

private theorem child_mem_subtrees {s c : MarkedTree μ} (h : c ∈ s.children) :
    c ∈ s.subtrees := by
  cases s with
  | leaf v => simp [children] at h
  | node v l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [subtrees, mem_subtrees_self]
  | mark m v c' =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp [subtrees, mem_subtrees_self]

private theorem length_lt_of_mem_children {s c : MarkedTree μ} (h : c ∈ s.children) :
    c.labels.length < s.labels.length := by
  cases s with
  | leaf v => simp [children] at h
  | node v l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [labels]
  | mark m v c' =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp [labels]

private theorem root_node (v : ℕ) (l r : MarkedTree μ) : (node v l r).root = v := rfl

private theorem root_mark (m : μ) (v : ℕ) (c : MarkedTree μ) : (mark m v c).root = v := rfl

private theorem map_root_subtrees (t : MarkedTree μ) : t.subtrees.map root = t.labels := by
  induction t with
  | leaf v => rfl
  | node v l r ihl ihr => simp [subtrees, labels, root_node, ihl, ihr]
  | mark m v c ih => simp [subtrees, labels, root_mark, ih]

private theorem mem_labels_iff {t : MarkedTree μ} {x : ℕ} :
    x ∈ t.labels ↔ ∃ s ∈ t.subtrees, s.root = x := by
  rw [← map_root_subtrees, List.mem_map]

private theorem root_mem_labels (t : MarkedTree μ) : t.root ∈ t.labels := by
  cases t <;> simp [root, labels]

private theorem eq_of_root_eq {t s s' : MarkedTree μ} (ht : t.labels.Nodup)
    (hs : s ∈ t.subtrees) (hs' : s' ∈ t.subtrees) (h : s.root = s'.root) : s = s' := by
  rw [← map_root_subtrees] at ht
  exact List.inj_on_of_nodup_map ht hs hs' h

private theorem labels_sublist {s t : MarkedTree μ} (h : s ∈ t.subtrees) :
    s.labels.Sublist t.labels := by
  induction t with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at h
    subst h; exact List.Sublist.refl _
  | node v l r ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Sublist.refl _
    · exact (ihl h).trans (List.Sublist.cons v (List.sublist_append_left _ _))
    · exact (ihr h).trans (List.Sublist.cons v (List.sublist_append_right _ _))
  | mark m v c ih =>
    simp only [subtrees, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Sublist.refl _
    · exact (ih h).trans (List.Sublist.cons v (List.Sublist.refl _))

private theorem marks_sublist {s t : MarkedTree μ} (h : s ∈ t.subtrees) :
    s.marks.Sublist t.marks := by
  induction t with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at h
    subst h; exact List.Sublist.refl _
  | node v l r ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Sublist.refl _
    · exact (ihl h).trans (List.sublist_append_left _ _)
    · exact (ihr h).trans (List.sublist_append_right _ _)
  | mark m v c ih =>
    simp only [subtrees, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Sublist.refl _
    · exact (ih h).trans (List.Sublist.cons m (List.Sublist.refl _))

private theorem mem_edges {t : MarkedTree μ} {x y : ℕ} :
    (x, y) ∈ t.edges ↔ ∃ s ∈ t.subtrees, s.root = x ∧ ∃ c ∈ s.children, c.root = y := by
  induction t with
  | leaf v => simp [edges, subtrees, children]
  | node v l r ihl ihr =>
    have hch : (node v l r).children = [l, r] := rfl
    simp only [edges, subtrees, List.mem_cons, List.mem_append, ihl, ihr, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨_, Or.inl rfl, rfl, l, by simp [hch], rfl⟩
      · exact ⟨_, Or.inl rfl, rfl, r, by simp [hch], rfl⟩
      · exact ⟨s, Or.inr (Or.inl hs), h⟩
      · exact ⟨s, Or.inr (Or.inr hs), h⟩
    · rintro ⟨s, rfl | hs | hs, rfl, c, hc, rfl⟩
      · rw [hch] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl, c, hc, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s, hs, rfl, c, hc, rfl⟩))
  | mark m v c ih =>
    have hch : (mark m v c).children = [c] := rfl
    simp only [edges, subtrees, List.mem_cons, ih, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨s, hs, h⟩)
      · exact ⟨_, Or.inl rfl, rfl, c, by simp [hch], rfl⟩
      · exact ⟨s, Or.inr hs, h⟩
    · rintro ⟨s, rfl | hs, rfl, c', hc, rfl⟩
      · rw [hch, List.mem_singleton] at hc
        subst hc; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨s, hs, rfl, c', hc, rfl⟩

private theorem mem_markedVertices {t : MarkedTree μ} {m : μ} {x : ℕ} :
    (m, x) ∈ t.markedVertices ↔ ∃ c, mark m x c ∈ t.subtrees := by
  induction t with
  | leaf v => simp [markedVertices, subtrees]
  | node v l r ihl ihr =>
    simp only [markedVertices, subtrees, List.mem_append, ihl, ihr, List.mem_cons,
      reduceCtorEq, false_or]
    constructor
    · rintro (⟨c, h⟩ | ⟨c, h⟩)
      · exact ⟨c, Or.inl h⟩
      · exact ⟨c, Or.inr h⟩
    · rintro ⟨c, h | h⟩
      · exact Or.inl ⟨c, h⟩
      · exact Or.inr ⟨c, h⟩
  | mark m' v c ih =>
    simp only [markedVertices, subtrees, List.mem_cons, ih, Prod.mk.injEq, mark.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨c', h⟩)
      · exact ⟨c, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨c', Or.inr h⟩
    · rintro ⟨c', ⟨rfl, rfl, rfl⟩ | h⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨c', h⟩

private theorem map_fst_markedVertices (t : MarkedTree μ) :
    t.markedVertices.map Prod.fst = t.marks := by
  induction t with
  | leaf v => rfl
  | node v l r ihl ihr => simp [markedVertices, marks, ihl, ihr]
  | mark m v c ih => simp [markedVertices, marks, ih]

private theorem map_snd_markedVertices_sublist (t : MarkedTree μ) :
    (t.markedVertices.map Prod.snd).Sublist t.labels := by
  induction t with
  | leaf v => simp [markedVertices]
  | node v l r ihl ihr =>
    simp only [markedVertices, labels, List.map_append]
    exact List.Sublist.cons v (List.Sublist.append ihl ihr)
  | mark m v c ih =>
    simp only [markedVertices, labels, List.map_cons]
    exact ih.cons_cons v

private theorem labels_eq_cons (t : MarkedTree μ) : t.labels = t.root :: t.labels.tail := by
  cases t <;> rfl

private theorem map_snd_edges_perm (t : MarkedTree μ) :
    (t.edges.map Prod.snd).Perm t.labels.tail := by
  induction t with
  | leaf v => simp [edges, labels]
  | node v l r ihl ihr =>
    simp only [edges, labels, List.map_cons, List.map_append, List.tail_cons]
    rw [labels_eq_cons l, labels_eq_cons r]
    refine List.Perm.trans ?_ (List.perm_middle.symm.cons l.root)
    exact ((ihl.append ihr).cons r.root).cons l.root
  | mark m v c ih =>
    simp only [edges, labels, List.map_cons, List.tail_cons]
    rw [labels_eq_cons c]
    exact ih.cons c.root

private theorem mem_edges_labels {t : MarkedTree μ} {x y : ℕ} (h : (x, y) ∈ t.edges) :
    x ∈ t.labels ∧ y ∈ t.labels := by
  obtain ⟨s, hs, rfl, c, hc, rfl⟩ := mem_edges.1 h
  exact ⟨(labels_sublist hs).subset (root_mem_labels s),
    (labels_sublist (mem_subtrees_trans hs (child_mem_subtrees hc))).subset (root_mem_labels c)⟩

private theorem ne_root_of_mem_edges {t : MarkedTree μ} (ht : t.labels.Nodup) {x y : ℕ}
    (h : (x, y) ∈ t.edges) : y ≠ t.root := by
  have hy : y ∈ t.labels.tail :=
    (map_snd_edges_perm t).subset (List.mem_map.2 ⟨(x, y), h, rfl⟩)
  rw [labels_eq_cons t] at ht
  rintro rfl
  exact (List.nodup_cons.1 ht).1 hy

private theorem parent_unique {t : MarkedTree μ} (ht : t.labels.Nodup) {x x' y : ℕ}
    (h : (x, y) ∈ t.edges) (h' : (x', y) ∈ t.edges) : x = x' := by
  rw [labels_eq_cons t, List.nodup_cons] at ht
  have hn := (map_snd_edges_perm t).nodup_iff.2 ht.2
  exact congrArg Prod.fst (List.inj_on_of_nodup_map hn h h' rfl)

private theorem exists_parent {t : MarkedTree μ} {y : ℕ} (hy : y ∈ t.labels)
    (hr : y ≠ t.root) : ∃ x, (x, y) ∈ t.edges := by
  rw [labels_eq_cons t, List.mem_cons] at hy
  obtain ⟨⟨x, y'⟩, h, rfl⟩ :=
    List.mem_map.1 ((map_snd_edges_perm t).symm.subset (hy.resolve_left hr))
  exact ⟨x, h⟩

private theorem mark_unique {t : MarkedTree μ} (ht : t.marks.Nodup) {m : μ} {x x' : ℕ}
    (h : (m, x) ∈ t.markedVertices) (h' : (m, x') ∈ t.markedVertices) : x = x' := by
  rw [← map_fst_markedVertices] at ht
  exact congrArg Prod.snd (List.inj_on_of_nodup_map ht h h' rfl)

private theorem vertex_unique {t : MarkedTree μ} (ht : t.labels.Nodup) {m m' : μ} {x : ℕ}
    (h : (m, x) ∈ t.markedVertices) (h' : (m', x) ∈ t.markedVertices) : m = m' := by
  have hn := ht.sublist (map_snd_markedVertices_sublist t)
  exact congrArg Prod.fst (List.inj_on_of_nodup_map hn h h' rfl)

private theorem mem_marks_iff {t : MarkedTree μ} {m : μ} :
    m ∈ t.marks ↔ ∃ x, (m, x) ∈ t.markedVertices := by
  rw [← map_fst_markedVertices, List.mem_map]
  constructor
  · rintro ⟨⟨m', x⟩, h, rfl⟩; exact ⟨x, h⟩
  · rintro ⟨x, h⟩; exact ⟨(m, x), h, rfl⟩

private theorem mem_labels_of_mem_markedVertices {t : MarkedTree μ} {m : μ} {x : ℕ}
    (h : (m, x) ∈ t.markedVertices) : x ∈ t.labels :=
  (map_snd_markedVertices_sublist t).subset (List.mem_map.2 ⟨(m, x), h, rfl⟩)

-- The children of the root of a subtree are its children in the whole tree.
private theorem mem_edges_root {t s : MarkedTree μ} (ht : t.labels.Nodup) (hs : s ∈ t.subtrees)
    {y : ℕ} : (s.root, y) ∈ t.edges ↔ ∃ c ∈ s.children, c.root = y := by
  constructor
  · intro h
    obtain ⟨s', hs', hr, h⟩ := mem_edges.1 h
    rwa [eq_of_root_eq ht hs' hs hr] at h
  · intro h
    exact mem_edges.2 ⟨s, hs, rfl, h⟩

private theorem mem_markedVertices_root {t s : MarkedTree μ} (ht : t.labels.Nodup)
    (hs : s ∈ t.subtrees) {m : μ} :
    (m, s.root) ∈ t.markedVertices ↔ ∃ c, s = mark m s.root c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_markedVertices.1 h
    exact ⟨c, eq_of_root_eq ht hs hc rfl⟩
  · rintro ⟨c, hc⟩
    exact mem_markedVertices.2 ⟨c, hc ▸ hs⟩

-- The labels of a subtree are closed under the children in the whole tree.
private theorem mem_labels_of_mem_edges {t s : MarkedTree μ} (ht : t.labels.Nodup)
    (hs : s ∈ t.subtrees) {x y : ℕ} (hx : x ∈ s.labels) (h : (x, y) ∈ t.edges) :
    y ∈ s.labels := by
  obtain ⟨u, hu, rfl⟩ := mem_labels_iff.1 hx
  obtain ⟨c, hc, rfl⟩ := (mem_edges_root ht (mem_subtrees_trans hs hu)).1 h
  exact (labels_sublist (mem_subtrees_trans hu (child_mem_subtrees hc))).subset
    (root_mem_labels c)

private theorem mem_marks_of_mem_markedVertices {t s : MarkedTree μ} (ht : t.labels.Nodup)
    (hs : s ∈ t.subtrees) {m : μ} {x : ℕ} (hx : x ∈ s.labels)
    (h : (m, x) ∈ t.markedVertices) : m ∈ s.marks := by
  obtain ⟨u, hu, rfl⟩ := mem_labels_iff.1 hx
  obtain ⟨c, hc⟩ := (mem_markedVertices_root ht (mem_subtrees_trans hs hu)).1 h
  refine (marks_sublist hu).subset ?_
  rw [hc]
  exact List.mem_cons_self

-- Every vertex of a subtree is reachable from its root by tree edges.
private theorem reflTransGen_edges {t s : MarkedTree μ} (hs : s ∈ t.subtrees) {y : ℕ}
    (hy : y ∈ s.labels) : Relation.ReflTransGen (fun a b => (a, b) ∈ t.edges) s.root y := by
  induction s with
  | leaf v =>
    simp only [labels, List.mem_singleton] at hy
    subst hy; exact .refl
  | node v l r ihl ihr =>
    simp only [labels, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact .refl
    · have hl : l ∈ (node v l r).children := by simp [children]
      exact .head (mem_edges.2 ⟨_, hs, rfl, l, hl, rfl⟩)
        (ihl (mem_subtrees_trans hs (child_mem_subtrees hl)) hy)
    · have hr : r ∈ (node v l r).children := by simp [children]
      exact .head (mem_edges.2 ⟨_, hs, rfl, r, hr, rfl⟩)
        (ihr (mem_subtrees_trans hs (child_mem_subtrees hr)) hy)
  | mark m v c ih =>
    simp only [labels, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact .refl
    · have hc : c ∈ (mark m v c).children := by simp [children]
      exact .head (mem_edges.2 ⟨_, hs, rfl, c, hc, rfl⟩)
        (ih (mem_subtrees_trans hs (child_mem_subtrees hc)) hy)

private theorem avoids_of_mem_subtrees {F : μ → μ → Prop} {t s : MarkedTree μ}
    (ht : t.Avoids F) (hs : s ∈ t.subtrees) : s.Avoids F := by
  induction t with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at hs
    subst hs; exact ht
  | node v l r ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ht
    · exact ihl ht.1 hs
    · exact ihr ht.2 hs
  | mark m v c ih =>
    simp only [subtrees, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ht
    · exact ih ht.2 hs

end MarkedTree

/-! ### Marks, the block graph and the forbidden pairs -/

namespace NetMark

variable {k : ℕ}

-- The index of the reticulation of a mark.
private def idx : NetMark k → Fin k
  | green i => i
  | attach i => i

-- The other parent of the same reticulation.
private def other : NetMark k → NetMark k
  | green i => attach i
  | attach i => green i

private theorem idx_other (m : NetMark k) : m.other.idx = m.idx := by
  cases m <;> rfl

private theorem eq_or_eq_other_of_idx_eq {m m' : NetMark k} (h : m'.idx = m.idx) :
    m' = m ∨ m' = m.other := by
  cases m <;> cases m' <;> simp_all [idx, other]

private theorem eq_attach_or_eq_green_iff (y : NetMark k) (j : Fin k) :
    (y = attach j ∨ y = green j) ↔ y.idx = j := by
  cases y <;> simp [idx, eq_comm]

end NetMark

private theorem blockArc_iff {k : ℕ} {D : NetMark k → Option (Fin k)} {b c : Option (Fin k)} :
    blockArc D b c ↔ ∃ m, c = some m.idx ∧ D m = b := by
  constructor
  · rintro ⟨i, rfl, h | h⟩
    · exact ⟨.attach i, rfl, h⟩
    · exact ⟨.green i, rfl, h⟩
  · rintro ⟨m, rfl, h⟩
    cases m with
    | green i => exact ⟨i, rfl, Or.inr h⟩
    | attach i => exact ⟨i, rfl, Or.inl h⟩

private theorem forbidden_iff {k : ℕ} {D : NetMark k → Option (Fin k)} {m y : NetMark k} :
    forbidden D m y ↔ y = m.other ∨
      (y.idx ≠ m.idx ∧ Relation.ReflTransGen (blockArc D) (some y.idx) (D m.other)) := by
  have key : ∀ (i : Fin k) (P : Fin k → Prop), (∃ j, j ≠ i ∧ (y = .attach j ∨ y = .green j) ∧
      P j) ↔ y.idx ≠ i ∧ P y.idx := by
    intro i P
    simp only [NetMark.eq_attach_or_eq_green_iff]
    constructor
    · rintro ⟨j, hj, rfl, h⟩; exact ⟨hj, h⟩
    · rintro ⟨hj, h⟩; exact ⟨_, hj, rfl, h⟩
  cases m with
  | green i => exact or_congr Iff.rfl (key i _)
  | attach i => exact or_congr Iff.rfl (key i _)

/-! ### The reassembled network -/

namespace Decorated

open MarkedTree

variable {k n : ℕ} {d : Decorated k} {D : NetMark k → Option (Fin k)}

private theorem mem_blockList (b : Option (Fin k)) : b ∈ blockList k := by
  cases b <;> simp [blockList]

private theorem labels_nodup (hd : d.WF n) (b : Option (Fin k)) : (d.block b).labels.Nodup :=
  (List.nodup_flatMap.1 (List.nodup_append.1 hd.1).1).1 b (mem_blockList b)

private theorem marks_nodup (hd : d.WF n) (b : Option (Fin k)) : (d.block b).marks.Nodup :=
  (List.nodup_flatMap.1 hd.2.2.1).1 b (mem_blockList b)

private theorem block_unique (hd : d.WF n) {b c : Option (Fin k)} {x : ℕ}
    (hb : x ∈ (d.block b).labels) (hc : x ∈ (d.block c).labels) : b = c := by
  have h := (List.nodup_flatMap.1 (List.nodup_append.1 hd.1).1).2
  have : Std.Symm (Function.onFun List.Disjoint fun b => (d.block b).labels) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  by_contra hne
  exact List.Pairwise.forall h (mem_blockList b) (mem_blockList c) hne hb hc

private theorem red_not_mem (hd : d.WF n) (i : Fin k) (b : Option (Fin k)) :
    d.red i ∉ (d.block b).labels := fun h =>
  (List.nodup_append.1 hd.1).2.2 _ (List.mem_flatMap.2 ⟨b, mem_blockList b, h⟩) _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩) rfl

private theorem red_injective (hd : d.WF n) : Function.Injective d.red := fun i j h =>
  List.inj_on_of_nodup_map (List.nodup_append.1 hd.1).2.1 (List.mem_finRange i)
    (List.mem_finRange j) h

private theorem mem_allLabels {x : ℕ} :
    x ∈ d.allLabels ↔ (∃ b, x ∈ (d.block b).labels) ∨ ∃ i, x = d.red i := by
  simp [allLabels, List.mem_flatMap, mem_blockList, eq_comm]

private theorem lt_of_mem_allLabels (hd : d.WF n) {x : ℕ} (h : x ∈ d.allLabels) : x < n := by
  have := hd.2.1 ▸ List.mem_toFinset.2 h
  simpa using this

private theorem adj_iff {x y : ℕ} : d.Adj x y ↔ (∃ b, (x, y) ∈ (d.block b).edges) ∨
    (∃ b m, (m, x) ∈ (d.block b).markedVertices ∧ y = d.red m.idx) ∨
    ∃ i, x = d.red i ∧ y = (d.block (some i)).root := by
  unfold Adj
  constructor
  · rintro (h | ⟨b, i, h | h, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, _, h, rfl⟩)
    · exact Or.inr (Or.inl ⟨b, _, h, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨b, m, h, rfl⟩ | h)
    · exact Or.inl h
    · cases m with
      | green i => exact Or.inr (Or.inl ⟨b, i, Or.inl h, rfl⟩)
      | attach i => exact Or.inr (Or.inl ⟨b, i, Or.inr h, rfl⟩)
    · exact Or.inr (Or.inr h)

private theorem adj_of_edges {b : Option (Fin k)} {x y : ℕ} (h : (x, y) ∈ (d.block b).edges) :
    d.Adj x y :=
  Or.inl ⟨b, h⟩

private theorem adj_of_markedVertices {b : Option (Fin k)} {m : NetMark k} {x : ℕ}
    (h : (m, x) ∈ (d.block b).markedVertices) : d.Adj x (d.red m.idx) :=
  adj_iff.2 (Or.inr (Or.inl ⟨b, m, h, rfl⟩))

private theorem adj_red (i : Fin k) : d.Adj (d.red i) (d.block (some i)).root :=
  Or.inr (Or.inr ⟨i, rfl, rfl⟩)

private theorem adj_mem {x y : ℕ} (h : d.Adj x y) : x ∈ d.allLabels ∧ y ∈ d.allLabels := by
  rcases adj_iff.1 h with ⟨b, he⟩ | ⟨b, m, hm, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact ⟨mem_allLabels.2 (Or.inl ⟨b, (mem_edges_labels he).1⟩),
      mem_allLabels.2 (Or.inl ⟨b, (mem_edges_labels he).2⟩)⟩
  · exact ⟨mem_allLabels.2 (Or.inl ⟨b, mem_labels_of_mem_markedVertices hm⟩),
      mem_allLabels.2 (Or.inr ⟨_, rfl⟩)⟩
  · exact ⟨mem_allLabels.2 (Or.inr ⟨_, rfl⟩),
      mem_allLabels.2 (Or.inl ⟨_, root_mem_labels _⟩)⟩

private theorem mem_of_transGen {x y : ℕ} (h : Relation.TransGen d.Adj x y) :
    x ∈ d.allLabels ∧ y ∈ d.allLabels := by
  induction h with
  | single h => exact adj_mem h
  | tail _ h ih => exact ⟨ih.1, (adj_mem h).2⟩

private theorem placed_of_mem (hD : d.PlacedBy D) {b : Option (Fin k)} {m : NetMark k} {x : ℕ}
    (h : (m, x) ∈ (d.block b).markedVertices) : D m = b :=
  (hD b m).1 (mem_marks_iff.2 ⟨x, h⟩)

private theorem vertex_eq (hd : d.WF n) (hD : d.PlacedBy D) {b c : Option (Fin k)}
    {m : NetMark k} {x x' : ℕ} (h : (m, x) ∈ (d.block b).markedVertices)
    (h' : (m, x') ∈ (d.block c).markedVertices) : x = x' := by
  have := (placed_of_mem hD h).symm.trans (placed_of_mem hD h')
  subst this
  exact mark_unique (marks_nodup hd b) h h'

private theorem mark_eq (hd : d.WF n) {b c : Option (Fin k)} {m m' : NetMark k} {x : ℕ}
    (h : (m, x) ∈ (d.block b).markedVertices) (h' : (m', x) ∈ (d.block c).markedVertices) :
    m = m' := by
  have := block_unique hd (mem_labels_of_mem_markedVertices h)
    (mem_labels_of_mem_markedVertices h')
  subst this
  exact vertex_unique (labels_nodup hd b) h h'

-- Every vertex of a block is reachable from the root of each subtree containing it.
private theorem reflTransGen_of_mem {b : Option (Fin k)} {s : MarkedTree (NetMark k)}
    (hs : s ∈ (d.block b).subtrees) {y : ℕ} (hy : y ∈ s.labels) :
    Relation.ReflTransGen d.Adj s.root y := by
  have h := reflTransGen_edges hs hy
  clear hy
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (adj_of_edges h)

private theorem exists_vertex_of_mem_marks {b : Option (Fin k)} {s : MarkedTree (NetMark k)}
    (hs : s ∈ (d.block b).subtrees) {m : NetMark k} (hm : m ∈ s.marks) :
    ∃ x, (m, x) ∈ (d.block b).markedVertices ∧ Relation.ReflTransGen d.Adj s.root x := by
  obtain ⟨x, hx⟩ := mem_marks_iff.1 hm
  obtain ⟨c, hc⟩ := mem_markedVertices.1 hx
  exact ⟨x, mem_markedVertices.2 ⟨c, mem_subtrees_trans hs hc⟩,
    reflTransGen_of_mem hs ((labels_sublist hc).subset (root_mem_labels (mark m x c)))⟩

private theorem transGen_root_of_blockArc (hD : d.PlacedBy D) {b c : Option (Fin k)}
    (h : blockArc D b c) : Relation.TransGen d.Adj (d.block b).root (d.block c).root := by
  obtain ⟨m, rfl, hm⟩ := blockArc_iff.1 h
  obtain ⟨x, hx, hr⟩ := exists_vertex_of_mem_marks (mem_subtrees_self _) ((hD b m).2 hm)
  exact (Relation.TransGen.tail' hr (adj_of_markedVertices hx)).tail (adj_red _)

private theorem reflTransGen_root_of_blockArc (hD : d.PlacedBy D) {b c : Option (Fin k)}
    (h : Relation.ReflTransGen (blockArc D) b c) :
    Relation.ReflTransGen d.Adj (d.block b).root (d.block c).root := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (transGen_root_of_blockArc hD h).to_reflTransGen

private theorem transGen_root_of_transGen_blockArc (hD : d.PlacedBy D) {b c : Option (Fin k)}
    (h : Relation.TransGen (blockArc D) b c) :
    Relation.TransGen d.Adj (d.block b).root (d.block c).root := by
  induction h with
  | single h => exact transGen_root_of_blockArc hD h
  | tail _ h ih => exact ih.trans (transGen_root_of_blockArc hD h)

/-! #### Acyclicity -/

-- `x` is the root of a subtree of block `b` with `h` labels, or the reticulation above block
-- `b`, with `h` larger than the size of that block.
private def Pos (d : Decorated k) (x : ℕ) (b : Option (Fin k)) (h : ℕ) : Prop :=
  (∃ s ∈ (d.block b).subtrees, s.root = x ∧ h = s.labels.length) ∨
    ∃ i, x = d.red i ∧ b = some i ∧ h = (d.block (some i)).labels.length + 1

private theorem exists_pos {x : ℕ} (hx : x ∈ d.allLabels) : ∃ b h, d.Pos x b h := by
  rcases mem_allLabels.1 hx with ⟨b, hb⟩ | ⟨i, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := mem_labels_iff.1 hb
    exact ⟨b, _, Or.inl ⟨s, hs, rfl, rfl⟩⟩
  · exact ⟨some i, _, Or.inr ⟨i, rfl, rfl, rfl⟩⟩

private theorem pos_step (hd : d.WF n) (hD : d.PlacedBy D) {x y : ℕ} {b b' : Option (Fin k)}
    {h h' : ℕ} (hxy : d.Adj x y) (hx : d.Pos x b h) (hy : d.Pos y b' h') :
    (b = b' ∧ h' < h) ∨ blockArc D b b' := by
  rcases adj_iff.1 hxy with ⟨e, he⟩ | ⟨e, m, hm, rfl⟩ | ⟨i, rfl, rfl⟩
  · obtain ⟨hxe, hye⟩ := mem_edges_labels he
    rcases hx with ⟨s, hs, rfl, rfl⟩ | ⟨i, rfl, -, -⟩
    swap
    · exact absurd hxe (red_not_mem hd i e)
    rcases hy with ⟨s', hs', rfl, rfl⟩ | ⟨j, rfl, -, -⟩
    swap
    · exact absurd hye (red_not_mem hd j e)
    have hb := block_unique hd ((labels_sublist hs).subset (root_mem_labels s)) hxe
    have hb' := block_unique hd ((labels_sublist hs').subset (root_mem_labels s')) hye
    subst hb hb'
    obtain ⟨c, hc, hcr⟩ := (mem_edges_root (labels_nodup hd _) hs).1 he
    have := eq_of_root_eq (labels_nodup hd _) (mem_subtrees_trans hs (child_mem_subtrees hc))
      hs' hcr
    subst this
    exact Or.inl ⟨rfl, length_lt_of_mem_children hc⟩
  · have hxe := mem_labels_of_mem_markedVertices hm
    rcases hx with ⟨s, hs, rfl, rfl⟩ | ⟨i, rfl, -, -⟩
    swap
    · exact absurd hxe (red_not_mem hd i e)
    have hb := block_unique hd ((labels_sublist hs).subset (root_mem_labels s)) hxe
    subst hb
    rcases hy with ⟨s', hs', hr, -⟩ | ⟨j, hj, rfl, -⟩
    · exact absurd (hr ▸ (labels_sublist hs').subset (root_mem_labels s')) (red_not_mem hd _ _)
    · exact Or.inr (blockArc_iff.2
        ⟨m, congrArg some (red_injective hd hj).symm, placed_of_mem hD hm⟩)
  · rcases hx with ⟨s, hs, hr, -⟩ | ⟨i', hi', rfl, rfl⟩
    · exact absurd (hr ▸ (labels_sublist hs).subset (root_mem_labels s)) (red_not_mem hd _ _)
    have := red_injective hd hi'
    subst this
    rcases hy with ⟨s', hs', hr', rfl⟩ | ⟨j, hj, -, -⟩
    · have hb := block_unique hd ((labels_sublist hs').subset (root_mem_labels s'))
        (hr' ▸ root_mem_labels (d.block (some i)))
      subst hb
      have := eq_of_root_eq (labels_nodup hd _) hs' (mem_subtrees_self _) hr'
      subst this
      exact Or.inl ⟨rfl, Nat.lt_succ_self _⟩
    · exact absurd (hj ▸ root_mem_labels _) (red_not_mem hd j _)

private theorem pos_transGen (hd : d.WF n) (hD : d.PlacedBy D) {x y : ℕ}
    (hxy : Relation.TransGen d.Adj x y) {b b' : Option (Fin k)} {h h' : ℕ}
    (hx : d.Pos x b h) (hy : d.Pos y b' h') :
    (b = b' ∧ h' < h) ∨ Relation.TransGen (blockArc D) b b' := by
  induction hxy generalizing b' h' with
  | single hxy =>
    rcases pos_step hd hD hxy hx hy with h | h
    · exact Or.inl h
    · exact Or.inr (.single h)
  | tail hxy hyz ih =>
    obtain ⟨c, hc, hp⟩ := exists_pos (adj_mem hyz).1
    rcases ih hp with ⟨rfl, h1⟩ | h1 <;> rcases pos_step hd hD hyz hp hy with ⟨rfl, h2⟩ | h2
    · exact Or.inl ⟨rfl, h2.trans h1⟩
    · exact Or.inr (.single h2)
    · exact Or.inr h1
    · exact Or.inr (h1.tail h2)

private theorem not_transGen_self (hd : d.WF n) (hD : d.PlacedBy D) (hB : BlockAcyclic D)
    (x : ℕ) : ¬ Relation.TransGen d.Adj x x := by
  intro hx
  obtain ⟨b, h, hp⟩ := exists_pos (mem_of_transGen hx).1
  rcases pos_transGen hd hD hx hp hp with ⟨-, h⟩ | h
  · exact lt_irrefl _ h
  · exact hB b h

/-! #### Reachability -/

-- `z` lies in a block reachable from block `c`, or is the reticulation above such a block.
private def Reach (D : NetMark k → Option (Fin k)) (d : Decorated k) (c : Option (Fin k))
    (z : ℕ) : Prop :=
  ∃ c', Relation.ReflTransGen (blockArc D) c c' ∧
    (z ∈ (d.block c').labels ∨ ∃ j, c' = some j ∧ z = d.red j)

private theorem reach_step (hd : d.WF n) (hD : d.PlacedBy D) {c : Option (Fin k)} {z z' : ℕ}
    (hz : Reach D d c z) (h : d.Adj z z') : Reach D d c z' := by
  obtain ⟨c', hc', hz⟩ := hz
  rcases adj_iff.1 h with ⟨e, he⟩ | ⟨e, m, hm, rfl⟩ | ⟨i, rfl, rfl⟩
  · obtain ⟨hze, hz'e⟩ := mem_edges_labels he
    rcases hz with hz | ⟨j, -, rfl⟩
    · have := block_unique hd hz hze
      subst this
      exact ⟨c', hc', Or.inl hz'e⟩
    · exact absurd hze (red_not_mem hd j e)
  · have hze := mem_labels_of_mem_markedVertices hm
    rcases hz with hz | ⟨j, -, rfl⟩
    · have := block_unique hd hz hze
      subst this
      exact ⟨some m.idx, hc'.tail (blockArc_iff.2 ⟨m, rfl, placed_of_mem hD hm⟩),
        Or.inr ⟨m.idx, rfl, rfl⟩⟩
    · exact absurd hze (red_not_mem hd j e)
  · rcases hz with hz | ⟨j, rfl, hj⟩
    · exact absurd hz (red_not_mem hd i c')
    · have := red_injective hd hj
      subst this
      exact ⟨some i, hc', Or.inl (root_mem_labels _)⟩

-- From the root of a subtree one reaches only its own vertices and the blocks reachable from
-- the reticulations of its marks.
private theorem reach_of_subtree (hd : d.WF n) (hD : d.PlacedBy D) {b : Option (Fin k)}
    {s : MarkedTree (NetMark k)} (hs : s ∈ (d.block b).subtrees) {z : ℕ}
    (h : Relation.ReflTransGen d.Adj s.root z) :
    z ∈ s.labels ∨ ∃ y ∈ s.marks, Reach D d (some y.idx) z := by
  induction h with
  | refl => exact Or.inl (root_mem_labels s)
  | tail _ hzz' ih =>
    rcases ih with hz | ⟨y, hy, hr⟩
    · have hzb := (labels_sublist hs).subset hz
      rcases adj_iff.1 hzz' with ⟨e, he⟩ | ⟨e, m, hm, rfl⟩ | ⟨i, rfl, rfl⟩
      · have := block_unique hd hzb (mem_edges_labels he).1
        subst this
        exact Or.inl (mem_labels_of_mem_edges (labels_nodup hd b) hs hz he)
      · have := block_unique hd hzb (mem_labels_of_mem_markedVertices hm)
        subst this
        exact Or.inr ⟨m, mem_marks_of_mem_markedVertices (labels_nodup hd b) hs hz hm,
          some m.idx, .refl, Or.inr ⟨m.idx, rfl, rfl⟩⟩
      · exact absurd hzb (red_not_mem hd i b)
    · exact Or.inr ⟨y, hy, reach_step hd hD hr hzz'⟩

private theorem reflTransGen_blockArc_none (hB : BlockAcyclic D) (b : Option (Fin k)) :
    Relation.ReflTransGen (blockArc D) none b := by
  have wf : WellFounded (blockArc D) :=
    (Digraph.isAcyclic_iff_wellFounded (G := ⟨blockArc D⟩)).1 hB
  induction b using wf.induction with
  | h b ih =>
    cases b with
    | none => exact .refl
    | some i => exact (ih _ ⟨i, rfl, Or.inl rfl⟩).tail ⟨i, rfl, Or.inl rfl⟩

private theorem exists_placed_none (hB : BlockAcyclic D) (hk : 0 < k) :
    ∃ m, D m = none := by
  rcases (reflTransGen_blockArc_none hB (some ⟨0, hk⟩)).cases_head with h | ⟨c, hc, -⟩
  · exact absurd h (by simp)
  · obtain ⟨m, -, hm⟩ := blockArc_iff.1 hc
    exact ⟨m, hm⟩

private theorem reach_rootLabel (hD : d.PlacedBy D) (hB : BlockAcyclic D) {x : ℕ}
    (hx : x ∈ d.allLabels) : Relation.ReflTransGen d.Adj d.rootLabel x := by
  rcases mem_allLabels.1 hx with ⟨b, hb⟩ | ⟨i, rfl⟩
  · exact (reflTransGen_root_of_blockArc hD (reflTransGen_blockArc_none hB b)).trans
      (reflTransGen_of_mem (mem_subtrees_self _) hb)
  · obtain ⟨x, hx, hr⟩ :=
      exists_vertex_of_mem_marks (mem_subtrees_self _) ((hD _ (.attach i)).2 rfl)
    exact ((reflTransGen_root_of_blockArc hD (reflTransGen_blockArc_none hB _)).trans hr).tail
      (adj_of_markedVertices hx)

end Decorated

namespace Decorated

open MarkedTree

variable {k n : ℕ} {d : Decorated k} {D : NetMark k → Option (Fin k)}

/-! #### Neighbours -/

private theorem adj_root_iff (hd : d.WF n) {b : Option (Fin k)} {s : MarkedTree (NetMark k)}
    (hs : s ∈ (d.block b).subtrees) {y : ℕ} :
    d.Adj s.root y ↔ (∃ c ∈ s.children, c.root = y) ∨
      ∃ m, (m, s.root) ∈ (d.block b).markedVertices ∧ y = d.red m.idx := by
  have hsb := (labels_sublist hs).subset (root_mem_labels s)
  constructor
  · intro h
    rcases adj_iff.1 h with ⟨e, he⟩ | ⟨e, m, hm, rfl⟩ | ⟨i, hi, rfl⟩
    · have := block_unique hd hsb (mem_edges_labels he).1
      subst this
      exact Or.inl ((mem_edges_root (labels_nodup hd _) hs).1 he)
    · have := block_unique hd hsb (mem_labels_of_mem_markedVertices hm)
      subst this
      exact Or.inr ⟨m, hm, rfl⟩
    · exact absurd (hi ▸ hsb) (red_not_mem hd i b)
  · rintro (h | ⟨m, hm, rfl⟩)
    · exact adj_of_edges ((mem_edges_root (labels_nodup hd b) hs).2 h)
    · exact adj_of_markedVertices hm

private theorem not_adj_leaf (hd : d.WF n) {b : Option (Fin k)} {x : ℕ}
    (hs : leaf x ∈ (d.block b).subtrees) (y : ℕ) : ¬ d.Adj x y := by
  intro h
  rcases (adj_root_iff hd hs).1 h with ⟨c, hc, -⟩ | ⟨m, hm, -⟩
  · simp [children] at hc
  · obtain ⟨c, hc⟩ := (mem_markedVertices_root (labels_nodup hd b) hs).1 hm
    cases hc

private theorem adj_node_iff (hd : d.WF n) {b : Option (Fin k)} {x : ℕ}
    {l r : MarkedTree (NetMark k)} (hs : node x l r ∈ (d.block b).subtrees) {y : ℕ} :
    d.Adj x y ↔ y = l.root ∨ y = r.root := by
  refine (adj_root_iff hd hs).trans ?_
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨m, hm, -⟩)
    · have hc' : c ∈ [l, r] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨c, hc⟩ := (mem_markedVertices_root (labels_nodup hd b) hs).1 hm
      cases hc
  · rintro (rfl | rfl)
    · exact Or.inl ⟨l, by simp [children], rfl⟩
    · exact Or.inl ⟨r, by simp [children], rfl⟩

private theorem adj_mark_iff (hd : d.WF n) {b : Option (Fin k)} {m : NetMark k} {x : ℕ}
    {c : MarkedTree (NetMark k)} (hs : mark m x c ∈ (d.block b).subtrees) {y : ℕ} :
    d.Adj x y ↔ y = c.root ∨ y = d.red m.idx := by
  refine (adj_root_iff hd hs).trans ?_
  constructor
  · rintro (⟨c', hc', rfl⟩ | ⟨m', hm', rfl⟩)
    · have hc'' : c' ∈ [c] := hc'
      rw [List.mem_singleton] at hc''
      subst hc''
      exact Or.inl rfl
    · obtain ⟨c'', hc''⟩ := (mem_markedVertices_root (labels_nodup hd b) hs).1 hm'
      injection hc'' with h1 h2 h3
      subst h1
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨c, by simp [children], rfl⟩
    · exact Or.inr ⟨m, (mem_markedVertices_root (labels_nodup hd b) hs).2 ⟨c, rfl⟩, rfl⟩

private theorem adj_red_iff (hd : d.WF n) {i : Fin k} {w : ℕ} :
    d.Adj (d.red i) w ↔ w = (d.block (some i)).root := by
  constructor
  · intro h
    rcases adj_iff.1 h with ⟨e, he⟩ | ⟨e, m, hm, -⟩ | ⟨j, hj, rfl⟩
    · exact absurd (mem_edges_labels he).1 (red_not_mem hd i e)
    · exact absurd (mem_labels_of_mem_markedVertices hm) (red_not_mem hd i e)
    · rw [red_injective hd hj]
  · rintro rfl
    exact adj_red i

private theorem adj_to_red_iff (hd : d.WF n) {i : Fin k} {u : ℕ} :
    d.Adj u (d.red i) ↔ ∃ b m, (m, u) ∈ (d.block b).markedVertices ∧ m.idx = i := by
  constructor
  · intro h
    rcases adj_iff.1 h with ⟨e, he⟩ | ⟨e, m, hm, hi⟩ | ⟨j, -, hj⟩
    · exact absurd (mem_edges_labels he).2 (red_not_mem hd i e)
    · exact ⟨e, m, hm, (red_injective hd hi).symm⟩
    · exact absurd (by rw [hj]; exact root_mem_labels _) (red_not_mem hd i (some j))
  · rintro ⟨b, m, hm, rfl⟩
    exact adj_of_markedVertices hm

private theorem adj_to_block_iff (hd : d.WF n) {b : Option (Fin k)} {y : ℕ}
    (hy : y ∈ (d.block b).labels) {u : ℕ} :
    d.Adj u y ↔ (u, y) ∈ (d.block b).edges ∨
      ∃ i, b = some i ∧ y = (d.block b).root ∧ u = d.red i := by
  constructor
  · intro h
    rcases adj_iff.1 h with ⟨e, he⟩ | ⟨e, m, hm, rfl⟩ | ⟨i, rfl, rfl⟩
    · have := block_unique hd hy (mem_edges_labels he).2
      subst this
      exact Or.inl he
    · exact absurd hy (red_not_mem hd _ b)
    · have := block_unique hd hy (root_mem_labels _)
      subst this
      exact Or.inr ⟨i, rfl, rfl, rfl⟩
  · rintro (h | ⟨i, rfl, rfl, rfl⟩)
    · exact adj_of_edges h
    · exact adj_red i

private theorem eq_of_adj_of_mem_edges (hd : d.WF n) {b : Option (Fin k)} {u v a : ℕ}
    (he : (u, v) ∈ (d.block b).edges) (h : d.Adj a v) : a = u := by
  rcases (adj_to_block_iff hd (mem_edges_labels he).2).1 h with h | ⟨i, -, h, -⟩
  · exact parent_unique (labels_nodup hd b) h he
  · exact absurd h (ne_root_of_mem_edges (labels_nodup hd b) he)

/-! #### No shortcut -/

private theorem no_shortcut (hd : d.WF n) (hD : d.PlacedBy D) (hB : BlockAcyclic D)
    (hav : ∀ b, (d.block b).Avoids (forbidden D)) {u v w : ℕ} (huv : d.Adj u v)
    (huw : d.Adj u w) (hwv : Relation.TransGen d.Adj w v) : False := by
  have hac := not_transGen_self hd hD hB
  have tree_case : ∀ {b}, (u, v) ∈ (d.block b).edges → False := by
    intro b he
    obtain ⟨a, hwa, hav'⟩ := Relation.TransGen.tail'_iff.1 hwv
    have := eq_of_adj_of_mem_edges hd he hav'
    subst this
    exact hac a (Relation.TransGen.head' huw hwa)
  rcases mem_allLabels.1 (adj_mem huv).1 with ⟨b, hb⟩ | ⟨i, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := mem_labels_iff.1 hb
    cases s with
    | leaf x => exact not_adj_leaf hd hs _ huv
    | node x l r =>
      rcases (adj_node_iff hd hs).1 huv with rfl | rfl
      · exact tree_case ((mem_edges_root (labels_nodup hd b) hs).2 ⟨l, by simp [children], rfl⟩)
      · exact tree_case ((mem_edges_root (labels_nodup hd b) hs).2 ⟨r, by simp [children], rfl⟩)
    | mark m x c =>
      have hxc : (x, c.root) ∈ (d.block b).edges :=
        (mem_edges_root (labels_nodup hd b) hs).2 ⟨c, by simp [children], rfl⟩
      rcases (adj_mark_iff hd hs).1 huv with rfl | rfl
      · exact tree_case hxc
      rcases (adj_mark_iff hd hs).1 huw with rfl | rfl
      swap
      · exact hac _ hwv
      obtain ⟨a, hwa, hared⟩ := Relation.TransGen.tail'_iff.1 hwv
      obtain ⟨e, m', hm', hidx⟩ := (adj_to_red_iff hd).1 hared
      have hmx : (m, x) ∈ (d.block b).markedVertices := mem_markedVertices.2 ⟨c, hs⟩
      rcases NetMark.eq_or_eq_other_of_idx_eq hidx with rfl | rfl
      · have := vertex_eq hd hD hm' hmx
        subst this
        exact hac _ (Relation.TransGen.head' huw hwa)
      have hcs : c ∈ (d.block b).subtrees :=
        mem_subtrees_trans hs (child_mem_subtrees (by simp [children]))
      have hsav : (mark m x c).Avoids (forbidden D) := avoids_of_mem_subtrees (hav b) hs
      have hae := mem_labels_of_mem_markedVertices hm'
      rcases reach_of_subtree hd hD hcs hwa with ha | ⟨y, hy, c', hc', ha | ⟨j, -, rfl⟩⟩
      · have := block_unique hd ((labels_sublist hcs).subset ha) hae
        subst this
        exact hsav.1 _ (mem_marks_of_mem_markedVertices (labels_nodup hd _) hcs ha hm')
          (forbidden_iff.2 (Or.inl rfl))
      · have := block_unique hd ha hae
        subst this
        by_cases hyi : y.idx = m.idx
        · rcases NetMark.eq_or_eq_other_of_idx_eq hyi with rfl | rfl
          · have hn := (marks_nodup hd b).sublist (marks_sublist hs)
            exact (List.nodup_cons.1 hn).1 hy
          · exact hsav.1 _ hy (forbidden_iff.2 (Or.inl rfl))
        · refine hsav.1 _ hy (forbidden_iff.2 (Or.inr ⟨hyi, ?_⟩))
          rw [placed_of_mem hD hm']
          exact hc'
      · exact red_not_mem hd j e hae
  · rw [adj_red_iff hd] at huv huw
    subst huv huw
    exact hac _ hwv

/-! #### Degrees -/

private theorem mem_allLabels_of_lt (hd : d.WF n) {x : ℕ} (hx : x < n) : x ∈ d.allLabels := by
  have : x ∈ d.allLabels.toFinset := hd.2.1 ▸ Finset.mem_range.2 hx
  exact List.mem_toFinset.1 this

private theorem inDegree_eq (hd : d.WF n) (v : Fin n) :
    inDegree (d.digraph n) v = {u : ℕ | d.Adj u v.1}.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun u => ⟨⟨u.1, lt_of_mem_allLabels hd (adj_mem u.2).1⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem outDegree_eq (hd : d.WF n) (v : Fin n) :
    Digraph.SecondNeighborhood.outDegree (d.digraph n) v = {w : ℕ | d.Adj v.1 w}.ncard := by
  rw [Digraph.SecondNeighborhood.outDegree, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.2⟩
      invFun := fun w => ⟨⟨w.1, lt_of_mem_allLabels hd (adj_mem w.2).2⟩, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem ncard_in_red (hd : d.WF n) (hD : d.PlacedBy D) (i : Fin k) :
    {u : ℕ | d.Adj u (d.red i)}.ncard = 2 := by
  obtain ⟨g, hg⟩ := mem_marks_iff.1 ((hD _ (NetMark.green i)).2 rfl)
  obtain ⟨p, hp⟩ := mem_marks_iff.1 ((hD _ (NetMark.attach i)).2 rfl)
  have : {u : ℕ | d.Adj u (d.red i)} = {g, p} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, adj_to_red_iff hd]
    constructor
    · rintro ⟨b, m, hm, hi⟩
      cases m with
      | green j =>
        cases hi
        exact Or.inl (vertex_eq hd hD hm hg)
      | attach j =>
        cases hi
        exact Or.inr (vertex_eq hd hD hm hp)
    · rintro (rfl | rfl)
      · exact ⟨_, _, hg, rfl⟩
      · exact ⟨_, _, hp, rfl⟩
  rw [this, Set.ncard_pair]
  rintro rfl
  exact absurd (mark_eq hd hg hp) (by simp)

private theorem ncard_out_red (hd : d.WF n) (i : Fin k) :
    {w : ℕ | d.Adj (d.red i) w}.ncard = 1 := by
  have : {w : ℕ | d.Adj (d.red i) w} = {(d.block (some i)).root} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, adj_red_iff hd]
  rw [this, Set.ncard_singleton]

private theorem in_root (hd : d.WF n) : {u : ℕ | d.Adj u (d.block none).root} = ∅ := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  rcases (adj_to_block_iff hd (root_mem_labels _)).1 h with h | ⟨i, hi, -, -⟩
  · exact ne_root_of_mem_edges (labels_nodup hd _) h rfl
  · cases hi

private theorem in_block (hd : d.WF n) {b : Option (Fin k)} {y : ℕ}
    (hy : y ∈ (d.block b).labels) (hr : y ≠ (d.block none).root) :
    ∃ u, {u' : ℕ | d.Adj u' y} = {u} := by
  by_cases hrb : y = (d.block b).root
  · cases b with
    | none => exact absurd hrb hr
    | some i =>
      refine ⟨d.red i, ?_⟩
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [adj_to_block_iff hd hy]
      constructor
      · rintro (h | ⟨j, hj, -, rfl⟩)
        · exact absurd hrb (ne_root_of_mem_edges (labels_nodup hd _) h)
        · rw [Option.some_inj.1 hj]
      · rintro rfl
        exact Or.inr ⟨i, rfl, hrb, rfl⟩
  · obtain ⟨p, hp⟩ := exists_parent hy hrb
    refine ⟨p, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [adj_to_block_iff hd hy]
    constructor
    · rintro (h | ⟨j, -, h, -⟩)
      · exact parent_unique (labels_nodup hd b) h hp
      · exact absurd h hrb
    · rintro rfl
      exact Or.inl hp

private theorem ncard_in_block_ne_two (hd : d.WF n) {b : Option (Fin k)} {y : ℕ}
    (hy : y ∈ (d.block b).labels) : {u : ℕ | d.Adj u y}.ncard ≠ 2 := by
  by_cases hr : y = (d.block none).root
  · subst hr
    rw [in_root hd, Set.ncard_empty]
    omega
  · obtain ⟨u, hu⟩ := in_block hd hy hr
    rw [hu, Set.ncard_singleton]
    omega

private theorem out_block (hd : d.WF n) {b : Option (Fin k)} {s : MarkedTree (NetMark k)}
    (hs : s ∈ (d.block b).subtrees) :
    (s.marks = [] ∧ {w : ℕ | d.Adj s.root w}.ncard = 0) ∨
      (s.children ≠ [] ∧ {w : ℕ | d.Adj s.root w}.ncard = 2) := by
  cases s with
  | leaf x =>
    refine Or.inl ⟨rfl, ?_⟩
    have : {w : ℕ | d.Adj x w} = ∅ := by
      ext w
      simpa using not_adj_leaf hd hs w
    change {w : ℕ | d.Adj x w}.ncard = 0
    rw [this, Set.ncard_empty]
  | node x l r =>
    refine Or.inr ⟨by simp [children], ?_⟩
    have : {w : ℕ | d.Adj x w} = {l.root, r.root} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact adj_node_iff hd hs
    change {w : ℕ | d.Adj x w}.ncard = 2
    rw [this, Set.ncard_pair]
    have hn := (labels_nodup hd b).sublist (labels_sublist hs)
    exact (List.nodup_append.1 (List.nodup_cons.1 hn).2).2.2 _ (root_mem_labels l) _
      (root_mem_labels r)
  | mark m x c =>
    refine Or.inr ⟨by simp [children], ?_⟩
    have : {w : ℕ | d.Adj x w} = {c.root, d.red m.idx} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact adj_mark_iff hd hs
    change {w : ℕ | d.Adj x w}.ncard = 2
    rw [this, Set.ncard_pair]
    intro h
    have hc := (labels_sublist (mem_subtrees_trans hs
      (child_mem_subtrees (c := c) (by simp [children])))).subset (root_mem_labels c)
    rw [h] at hc
    exact red_not_mem hd _ b hc

/-! #### Paths on `Fin n` -/

private theorem transGen_fin (hd : d.WF n) {a b : ℕ} (h : Relation.TransGen d.Adj a b)
    (ha : a < n) (hb : b < n) : Relation.TransGen (d.digraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  revert hb
  induction h with
  | single h => exact fun _ => .single h
  | tail _ h2 ih => exact fun _ => (ih (lt_of_mem_allLabels hd (adj_mem h2).1)).tail h2

private theorem reflTransGen_fin (hd : d.WF n) {a b : ℕ} (h : Relation.ReflTransGen d.Adj a b)
    (ha : a < n) (hb : b < n) :
    Relation.ReflTransGen (d.digraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact .refl
  · exact (transGen_fin hd h ha hb).to_reflTransGen

private theorem transGen_val {a b : Fin n} (h : Relation.TransGen (d.digraph n).Adj a b) :
    Relation.TransGen d.Adj a.1 b.1 := by
  induction h with
  | single h => exact .single h
  | tail _ h ih => exact ih.tail h

/-! #### Normality -/

private theorem isNormal_of (hk : 0 < k) (hd : d.WF n) (hD : d.PlacedBy D) (hB : BlockAcyclic D)
    (hav : ∀ b, (d.block b).Avoids (forbidden D)) :
    IsNormal (d.digraph n)
      ⟨d.rootLabel, lt_of_mem_allLabels hd (mem_allLabels.2 (Or.inl ⟨none,
        root_mem_labels _⟩))⟩ := by
  set r : Fin n := ⟨d.rootLabel, lt_of_mem_allLabels hd (mem_allLabels.2 (Or.inl ⟨none,
        root_mem_labels _⟩))⟩ with hr
  have hacyc : (d.digraph n).IsAcyclic := fun v hv =>
    not_transGen_self hd hD hB v.1 (transGen_val hv)
  have hreach : ∀ v, Relation.ReflTransGen (d.digraph n).Adj r v := fun v =>
    reflTransGen_fin hd (reach_rootLabel hD hB (mem_allLabels_of_lt hd v.2)) _ _
  have hin : inDegree (d.digraph n) r = 0 := by
    rw [inDegree_eq hd]
    change {u : ℕ | d.Adj u (d.block none).root}.ncard = 0
    rw [in_root hd, Set.ncard_empty]
  have hout : Digraph.SecondNeighborhood.outDegree (d.digraph n) r = 2 := by
    rw [outDegree_eq hd]
    rcases out_block hd (mem_subtrees_self (d.block none)) with ⟨hm, -⟩ | ⟨-, h⟩
    · obtain ⟨m, hm'⟩ := exists_placed_none hB hk
      have := (hD none m).2 hm'
      rw [hm] at this
      exact absurd this List.not_mem_nil
    · exact h
  have hother : ∀ v, v ≠ r →
      (inDegree (d.digraph n) v = 1 ∧
        (Digraph.SecondNeighborhood.outDegree (d.digraph n) v = 0 ∨
          Digraph.SecondNeighborhood.outDegree (d.digraph n) v = 2)) ∨
      (inDegree (d.digraph n) v = 2 ∧
        Digraph.SecondNeighborhood.outDegree (d.digraph n) v = 1) := by
    intro v hv
    rw [inDegree_eq hd, outDegree_eq hd]
    rcases mem_allLabels.1 (mem_allLabels_of_lt hd v.2) with ⟨b, hb⟩ | ⟨i, hi⟩
    · left
      have hne : v.1 ≠ (d.block none).root := fun h => hv (Fin.ext h)
      obtain ⟨u, hu⟩ := in_block hd hb hne
      refine ⟨by rw [hu, Set.ncard_singleton], ?_⟩
      obtain ⟨s, hs, hsv⟩ := mem_labels_iff.1 hb
      rw [← hsv]
      rcases out_block hd hs with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · right
      rw [hi]
      exact ⟨ncard_in_red hd hD i, ncard_out_red hd i⟩
  have htc : ∀ v, Digraph.SecondNeighborhood.outDegree (d.digraph n) v ≠ 0 →
      ∃ w, (d.digraph n).Adj v w ∧ ¬ IsReticulation (d.digraph n) w := by
    intro v hv
    rw [outDegree_eq hd] at hv
    have hw : ∀ (b : Option (Fin k)) (y : ℕ), y ∈ (d.block b).labels → d.Adj v.1 y →
        ∃ w, (d.digraph n).Adj v w ∧ ¬ IsReticulation (d.digraph n) w := by
      intro b y hy hvy
      refine ⟨⟨y, lt_of_mem_allLabels hd (mem_allLabels.2 (Or.inl ⟨b, hy⟩))⟩, hvy, ?_⟩
      rw [IsReticulation, inDegree_eq hd]
      exact ncard_in_block_ne_two hd hy
    rcases mem_allLabels.1 (mem_allLabels_of_lt hd v.2) with ⟨b, hb⟩ | ⟨i, hi⟩
    · obtain ⟨s, hs, hsv⟩ := mem_labels_iff.1 hb
      rw [← hsv] at hv
      rcases out_block hd hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hv
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
        refine hw b c.root ((labels_sublist (mem_subtrees_trans hs (child_mem_subtrees hc))).subset
          (root_mem_labels c)) ?_
        rw [← hsv]
        exact (adj_root_iff hd hs).2 (Or.inl ⟨c, hc, rfl⟩)
    · refine hw (some i) _ (root_mem_labels _) ?_
      rw [hi]
      exact adj_red i
  exact ⟨⟨⟨hacyc, hreach, hin, hout, hother⟩, htc⟩, fun u v w huv huw hwv =>
    no_shortcut hd hD hB hav huv huw (transGen_val hwv)⟩

private theorem of_isNormal (hd : d.WF n) (hD : d.PlacedBy D) {r : Fin n}
    (hN : IsNormal (d.digraph n) r) :
    BlockAcyclic D ∧ ∀ b, (d.block b).Avoids (forbidden D) := by
  have hac : ∀ x : ℕ, ¬ Relation.TransGen d.Adj x x := fun x hx => by
    have hx' := lt_of_mem_allLabels hd (mem_of_transGen hx).1
    exact hN.1.1.1 ⟨x, hx'⟩ (transGen_fin hd hx hx' hx')
  have hB : BlockAcyclic D := fun b hb => hac _ (transGen_root_of_transGen_blockArc hD hb)
  have hcl : ∀ u v w : ℕ, d.Adj u v → d.Adj u w → Relation.TransGen d.Adj w v → False := by
    intro u v w huv huw hwv
    have hu := lt_of_mem_allLabels hd (adj_mem huv).1
    have hv := lt_of_mem_allLabels hd (adj_mem huv).2
    have hw := lt_of_mem_allLabels hd (adj_mem huw).2
    exact hN.2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv huw (transGen_fin hd hwv hw hv)
  refine ⟨hB, fun b => ?_⟩
  suffices h : ∀ s ∈ (d.block b).subtrees, s.Avoids (forbidden D) from
    h _ (mem_subtrees_self _)
  intro s hs
  induction s with
  | leaf v => trivial
  | node v l r ihl ihr =>
    exact ⟨ihl (mem_subtrees_trans hs (child_mem_subtrees (by simp [children]))),
      ihr (mem_subtrees_trans hs (child_mem_subtrees (by simp [children])))⟩
  | mark m x c ih =>
    have hcs : c ∈ (d.block b).subtrees :=
      mem_subtrees_trans hs (child_mem_subtrees (by simp [children]))
    refine ⟨fun y hy hF => ?_, ih hcs⟩
    have hxc : (x, c.root) ∈ (d.block b).edges :=
      (mem_edges_root (labels_nodup hd b) hs).2 ⟨c, by simp [children], rfl⟩
    have hmx : (m, x) ∈ (d.block b).markedVertices := mem_markedVertices.2 ⟨c, hs⟩
    obtain ⟨a, e, hra, ha⟩ : ∃ a e, Relation.ReflTransGen d.Adj c.root a ∧
        (m.other, a) ∈ (d.block e).markedVertices := by
      rcases forbidden_iff.1 hF with rfl | ⟨-, hr⟩
      · obtain ⟨a, ha, hra⟩ := exists_vertex_of_mem_marks hcs hy
        exact ⟨a, b, hra, ha⟩
      · obtain ⟨x', hx', hrx'⟩ := exists_vertex_of_mem_marks hcs hy
        obtain ⟨a, ha, hra⟩ :=
          exists_vertex_of_mem_marks (mem_subtrees_self _) ((hD _ m.other).2 rfl)
        refine ⟨a, _, ?_, ha⟩
        exact ((hrx'.tail (adj_of_markedVertices hx')).tail (adj_red _)).trans
          ((reflTransGen_root_of_blockArc hD hr).trans hra)
    have hared := adj_of_markedVertices ha
    rw [NetMark.idx_other] at hared
    exact hcl x (d.red m.idx) c.root (adj_of_markedVertices hmx) (adj_of_edges hxc)
      (Relation.TransGen.tail' hra hared)

end Decorated

namespace Decorated

open MarkedTree

variable {k n : ℕ} {d : Decorated k}

/-! #### Placements and finiteness -/

private theorem mark_block_unique (hd : d.WF n) {b c : Option (Fin k)} {m : NetMark k}
    (hb : m ∈ (d.block b).marks) (hc : m ∈ (d.block c).marks) : b = c := by
  have h := (List.nodup_flatMap.1 hd.2.2.1).2
  have : Std.Symm (Function.onFun List.Disjoint fun b => (d.block b).marks) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  by_contra hne
  exact List.Pairwise.forall h (mem_blockList b) (mem_blockList c) hne hb hc

private theorem exists_mem_marks (hd : d.WF n) (m : NetMark k) :
    ∃ b, m ∈ (d.block b).marks := by
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 (hd.2.2.2.1 m)
  exact ⟨b, hb⟩

private theorem placedBy_unique (hd : d.WF n) {D D' : NetMark k → Option (Fin k)}
    (hD : d.PlacedBy D) (hD' : d.PlacedBy D') : D = D' := by
  funext m
  obtain ⟨b, hb⟩ := exists_mem_marks hd m
  exact ((hD b m).1 hb).trans ((hD' b m).1 hb).symm

private theorem avoids_false {μ : Type} (t : MarkedTree μ) : t.Avoids fun _ _ => False := by
  induction t with
  | leaf v => trivial
  | node v l r ihl ihr => exact ⟨ihl, ihr⟩
  | mark m v c ih => exact ⟨fun _ _ h => h, ih⟩

private theorem finite_wf (k n : ℕ) : {d : Decorated k | d.WF n}.Finite := by
  classical
  set A : Set (MarkedTree (NetMark k)) := ⋃ X : Finset (NetMark k),
    ⋃ S : (Finset.range n).powerset, markedTrees (fun _ _ => False) X S.1 with hA
  have hAf : A.Finite :=
    Set.finite_iUnion fun X => Set.finite_iUnion fun S => markedTrees_finite _ X S.1
  have hsub : ∀ d : Decorated k, d.WF n → ∀ b, d.block b ∈ A := by
    intro d hd b
    simp only [hA, Set.mem_iUnion]
    refine ⟨(d.block b).marks.toFinset, ⟨(d.block b).labels.toFinset, ?_⟩, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_range.2 (lt_of_mem_allLabels hd
        (mem_allLabels.2 (Or.inl ⟨b, List.mem_toFinset.1 hx⟩)))
    · exact ⟨labels_nodup hd b, rfl, marks_nodup hd b, rfl, hd.2.2.2.2 b, avoids_false _⟩
  have hred : ∀ d : Decorated k, d.WF n → ∀ i, d.red i ∈ Set.Iio n := fun d hd i =>
    lt_of_mem_allLabels hd (mem_allLabels.2 (Or.inr ⟨i, rfl⟩))
  let f : Decorated k → (Option (Fin k) → MarkedTree (NetMark k)) × (Fin k → ℕ) :=
    fun d => (d.block, d.red)
  have hf : Function.Injective f := by
    rintro ⟨b, r⟩ ⟨b', r'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hfin := ((Set.Finite.pi fun _ : Option (Fin k) => hAf).prod
    (Set.Finite.pi fun _ : Fin k => Set.finite_Iio n)).preimage hf.injOn
  exact hfin.subset fun d hd => ⟨fun b _ => hsub d hd b, fun i _ => hred d hd i⟩

end Decorated
section Interface

-- Every well-formed tuple has a placement.
theorem Decorated.exists_placedBy {k n : ℕ} (d : Decorated k) (hd : d.WF n) :
    ∃ D, d.PlacedBy D := by
  choose D hD using Decorated.exists_mem_marks hd
  exact ⟨D, fun b x => ⟨fun h => Decorated.mark_block_unique hd (hD x) h, fun h => h ▸ hD x⟩⟩

-- Normality of the reassembled network in terms of the placement.
theorem Decorated.normal_iff {k n : ℕ} (hk : 0 < k) (d : Decorated k) (hd : d.WF n)
    (D : NetMark k → Option (Fin k)) (hD : d.PlacedBy D) :
    (∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r) ↔
      BlockAcyclic D ∧ ∀ b, (d.block b).Avoids (forbidden D) := by
  constructor
  · rintro ⟨r, -, hN⟩
    exact Decorated.of_isNormal hd hD hN
  · rintro ⟨hB, hav⟩
    exact ⟨_, rfl, Decorated.isNormal_of hk hd hD hB hav⟩

open Classical in
-- Splitting the normal tuples by their placement.
theorem card_decorated_normal_eq_sum (k n : ℕ) (hk : 0 < k) :
    Nat.card {d : Decorated k //
        d.WF n ∧ ∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r} =
      ∑ D ∈ Finset.univ.filter (fun D : NetMark k → Option (Fin k) => BlockAcyclic D),
        Nat.card {d : Decorated k //
          d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)} := by
  have hfin : ∀ D : NetMark k → Option (Fin k),
      {d : Decorated k | d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)}.Finite :=
    fun D => (Decorated.finite_wf k n).subset fun d hd => hd.1
  set F := (Finset.univ.filter fun D : NetMark k → Option (Fin k) => BlockAcyclic D).biUnion
    fun D => (hfin D).toFinset with hF
  have hS : {d : Decorated k | d.WF n ∧
      ∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r} = ↑F := by
    ext d
    simp only [Set.mem_ofPred_eq, hF, Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.Finite.coe_toFinset, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hd, hN⟩
      obtain ⟨D, hD⟩ := d.exists_placedBy hd
      obtain ⟨hB, hav⟩ := (d.normal_iff hk hd D hD).1 hN
      exact ⟨D, hB, hd, hD, hav⟩
    · rintro ⟨D, hB, hd, hD, hav⟩
      exact ⟨hd, (d.normal_iff hk hd D hD).2 ⟨hB, hav⟩⟩
  have hdisj : ((Finset.univ.filter fun D : NetMark k → Option (Fin k) => BlockAcyclic D) :
      Set (NetMark k → Option (Fin k))).PairwiseDisjoint fun D => (hfin D).toFinset := by
    intro D _ D' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d h h'
    rw [Set.Finite.mem_toFinset] at h h'
    exact hne (Decorated.placedBy_unique h.1 h.2.1 h'.2.1)
  calc Nat.card {d : Decorated k //
        d.WF n ∧ ∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r}
      = Nat.card (↑F : Set (Decorated k)) := by rw [← hS]; rfl
    _ = F.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ = _ := by
      rw [hF, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Set.ncard_eq_toFinset_card _ (hfin D), ← Nat.card_coe_set_eq]
      rfl

-- The number of ways to split the finite label set `β` into fibres indexed by `ι` and put one of
-- `a j m` structures on the fibre of index `j` and size `m`.
private noncomputable def tupleCount {ι : Type} [Fintype ι] (a : ι → ℕ → ℕ) (β : Type) [Fintype β]
    [DecidableEq β] : ℕ :=
  ∑ f : β → ι, ∏ j, a j (Nat.card {x // f x = j})

-- Invariance under relabelling the labels.
private theorem tupleCount_congr {ι : Type} [Fintype ι] (a : ι → ℕ → ℕ) {β γ : Type} [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (e : β ≃ γ) :
    tupleCount a β = tupleCount a γ := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun f => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun x => by simp)

-- Invariance under renaming the indices.
private theorem tupleCount_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (a : ι → ℕ → ℕ)
    (β : Type) [Fintype β] [DecidableEq β] :
    tupleCount a β = tupleCount (fun j => a (e j)) β := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl β) e) _ _ fun f => ?_
  refine Fintype.prod_equiv e _ _ fun j => ?_
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)

-- Splitting off the fibre of `none`.
private theorem tupleCount_option {α : Type} [Fintype α] (a : Option α → ℕ → ℕ) (β : Type)
    [Fintype β] [DecidableEq β] :
    tupleCount a β =
      ∑ S : Finset β, a none S.card * tupleCount (fun j => a (some j)) {x // x ∉ S} := by
  classical
  unfold tupleCount
  simp_rw [Fintype.prod_option]
  rw [← Finset.sum_fiberwise Finset.univ
    (fun f : β → Option α => Finset.univ.filter fun x => f x = none)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun h _ x => if hx : x ∈ S then none else some (h ⟨x, hx⟩))
    ?_ ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro h _ h' _ hh
    funext y
    have := congrFun hh y.1
    simpa [y.2] using this
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hne : ∀ y : {x // x ∉ S}, ∃ v, f y = some v := by
      intro y
      have : f y ≠ none := by
        intro h
        exact y.2 (hf ▸ by simp [h])
      exact Option.ne_none_iff_exists'.1 this
    choose h hh using hne
    refine ⟨h, Finset.mem_univ _, ?_⟩
    funext x
    by_cases hx : x ∈ S
    · have : x ∈ Finset.univ.filter fun x => f x = none := hf ▸ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [hx, this]
    · simp [hx, hh ⟨x, hx⟩]
  · intro h _
    congr 1
    · congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans
        (Equiv.subtypeEquivRight fun x => ?_))
      by_cases hx : x ∈ S <;> simp [hx]


-- A sum over the subsets of `Fin n` of a function of the size equals the sum over the subsets of
-- `range n`.
private theorem sum_finset_fin (n : ℕ) (g : ℕ → ℕ) :
    ∑ S : Finset (Fin n), g S.card = ∑ S ∈ (Finset.range n).powerset, g S.card := by
  rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.sum_powerset]
  simp [Finset.sum_powersetCard]

private theorem tupleCount_option_fin {α : Type} [Fintype α] (a : Option α → ℕ → ℕ) (n : ℕ) :
    tupleCount a (Fin n) = ∑ S ∈ (Finset.range n).powerset,
      a none S.card * tupleCount (fun j => a (some j)) (Fin (n - S.card)) := by
  rw [tupleCount_option, ← sum_finset_fin n
    (fun m => a none m * tupleCount (fun j => a (some j)) (Fin (n - m)))]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  refine tupleCount_congr _ (Fintype.equivFinOfCardEq ?_)
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

-- The exponential generating function of labelled tuples is the product of the exponential
-- generating functions of the factors.
private theorem egf_tupleCount (ι : Type) [Fintype ι] (a : ι → ℕ → ℕ) :
    PowerSeries.mk (fun n => (tupleCount a (Fin n) : ℚ) / n.factorial) =
      ∏ j, PowerSeries.mk (fun n => (a j n : ℚ) / n.factorial) := by
  revert a
  refine Fintype.induction_empty_option (P := fun ι [Fintype ι] => ∀ a : ι → ℕ → ℕ,
    PowerSeries.mk (fun n => (tupleCount a (Fin n) : ℚ) / n.factorial) =
      ∏ j, PowerSeries.mk (fun n => (a j n : ℚ) / n.factorial)) ?_ ?_ ?_ ι
  · intro α β _ e ih a
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [← Fintype.prod_equiv e (fun j => PowerSeries.mk (fun n => (a (e j) n : ℚ) /
      n.factorial)) _ (fun j => rfl)]
    simp_rw [tupleCount_reindex e a]
    exact ih _
  · intro a
    ext n
    rcases n with _ | n <;> simp [tupleCount]
  · intro α _ ih a
    rw [MathlibExt.GraphTheory.TournamentScoreSequenceWanted.egf_mul _
      (fun n => tupleCount (fun j => a (some j)) (Fin n)) _ (tupleCount_option_fin a),
      ih, Fintype.prod_option]


-- The labels in `Fin n` sent to `j` by `f`, as natural numbers.
private def fibre {n : ℕ} {ι : Type} [DecidableEq ι] (f : Fin n → ι) (j : ι) : Finset ℕ :=
  (Finset.univ.filter fun x => f x = j).map Fin.valEmbedding

private theorem mem_fibre {n : ℕ} {ι : Type} [DecidableEq ι] {f : Fin n → ι} {j : ι} {x : ℕ} :
    x ∈ fibre f j ↔ ∃ h : x < n, f ⟨x, h⟩ = j := by
  simp only [fibre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

private theorem card_fibre {n : ℕ} {ι : Type} [DecidableEq ι] (f : Fin n → ι) (j : ι) :
    (fibre f j).card = Nat.card {x // f x = j} := by
  rw [fibre, Finset.card_map, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem eq_of_fibre {n : ℕ} {ι : Type} [DecidableEq ι] {f g : Fin n → ι}
    (h : ∀ j, fibre f j = fibre g j) : f = g := by
  funext x
  obtain ⟨_, hx⟩ := mem_fibre.1 (h (f x) ▸ mem_fibre.2 ⟨x.2, rfl⟩ : x.1 ∈ fibre g (f x))
  exact hx.symm

private theorem mem_markedTrees {μ : Type} [DecidableEq μ] {F : μ → μ → Prop} {X : Finset μ}
    {S : Finset ℕ} {t : MarkedTree μ} :
    t ∈ markedTrees F X S ↔ t.labels.Nodup ∧ t.labels.toFinset = S ∧ t.marks.Nodup ∧
      t.marks.toFinset = X ∧ t.Canonical ∧ t.Avoids F :=
  Iff.rfl

private theorem mem_blockList {k : ℕ} (b : Option (Fin k)) : b ∈ Decorated.blockList k := by
  cases b <;> simp [Decorated.blockList]

private theorem nodup_blockList (k : ℕ) : (Decorated.blockList k).Nodup := by
  simp only [Decorated.blockList, List.nodup_cons, List.mem_map, reduceCtorEq, and_false,
    exists_false, not_false_eq_true, true_and]
  exact (List.nodup_finRange k).map (Option.some_injective _)

private theorem nodup_flatMap_blockList {k : ℕ} {α : Type} (g : Option (Fin k) → List α) :
    ((Decorated.blockList k).flatMap g).Nodup ↔
      (∀ b, (g b).Nodup) ∧ ∀ x b b', x ∈ g b → x ∈ g b' → b = b' := by
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => h1 b (mem_blockList b), fun x b b' hb hb' => ?_⟩
    by_contra hne
    have : Std.Symm (Function.onFun List.Disjoint g) := ⟨fun _ _ h => List.Disjoint.symm h⟩
    exact h2.forall (mem_blockList b) (mem_blockList b') hne hb hb'
  · rintro ⟨h1, h2⟩
    exact ⟨fun b _ => h1 b, (nodup_blockList k).pairwise_of_forall_ne
      fun b _ b' _ hne x hb hb' => hne (h2 x b b' hb hb')⟩

private theorem mem_allLabels {k : ℕ} (d : Decorated k) (x : ℕ) :
    x ∈ d.allLabels ↔ (∃ b, x ∈ (d.block b).labels) ∨ ∃ i, d.red i = x := by
  simp [Decorated.allLabels, mem_blockList]

private theorem mem_allMarks {k : ℕ} (d : Decorated k) (x : NetMark k) :
    x ∈ d.allMarks ↔ ∃ b, x ∈ (d.block b).marks := by
  simp [Decorated.allMarks, mem_blockList]

-- `f` sends exactly `red i` to `inl i` and exactly the labels of block `b` to `inr b`, and the
-- blocks are the trees of their fibres.
private def Compat {k n : ℕ} (D : NetMark k → Option (Fin k))
    (f : Fin n → Fin k ⊕ Option (Fin k)) (d : Decorated k) : Prop :=
  (∀ i, fibre f (.inl i) = {d.red i}) ∧
    ∀ b, d.block b ∈ markedTrees (forbidden D) (placedIn D b) (fibre f (.inr b))

private theorem Compat.spec {k n : ℕ} {D : NetMark k → Option (Fin k)}
    {f : Fin n → Fin k ⊕ Option (Fin k)} {d : Decorated k} (h : Compat D f d) :
    d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D) := by
  obtain ⟨hr, ht⟩ := h
  have hred (i : Fin k) (x : ℕ) : x ∈ fibre f (.inl i) ↔ x = d.red i := by
    rw [hr i, Finset.mem_singleton]
  have hlab (b : Option (Fin k)) (x : ℕ) : x ∈ (d.block b).labels ↔ x ∈ fibre f (.inr b) := by
    rw [← (mem_markedTrees.1 (ht b)).2.1, List.mem_toFinset]
  have hdisj (x : ℕ) (j j' : Fin k ⊕ Option (Fin k)) (h : x ∈ fibre f j)
      (h' : x ∈ fibre f j') : j = j' := by
    obtain ⟨_, rfl⟩ := mem_fibre.1 h
    obtain ⟨_, rfl⟩ := mem_fibre.1 h'
    rfl
  have hmark (b : Option (Fin k)) (x : NetMark k) : x ∈ (d.block b).marks ↔ D x = b := by
    rw [← List.mem_toFinset, (mem_markedTrees.1 (ht b)).2.2.2.1]
    simp [placedIn]
  refine ⟨⟨?_, ?_, ?_, fun x => (mem_allMarks d x).2 ⟨D x, (hmark _ x).2 rfl⟩,
    fun b => (mem_markedTrees.1 (ht b)).2.2.2.2.1⟩, hmark,
    fun b => (mem_markedTrees.1 (ht b)).2.2.2.2.2⟩
  · rw [Decorated.allLabels, List.nodup_append, nodup_flatMap_blockList]
    refine ⟨⟨fun b => (mem_markedTrees.1 (ht b)).1, fun x b b' h h' =>
      Sum.inr_injective (hdisj x _ _ ((hlab b x).1 h) ((hlab b' x).1 h'))⟩,
      (List.nodup_finRange k).map fun i i' hii =>
        Sum.inl_injective (hdisj (d.red i) _ _ ((hred i _).2 rfl) ((hred i' _).2 hii)), ?_⟩
    intro x hx y hy hxy
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact Sum.inr_ne_inl (hdisj x _ _ ((hlab b x).1 hb) ((hred i x).2 hxy))
  · ext x
    rw [List.mem_toFinset, mem_allLabels, Finset.mem_range]
    constructor
    · rintro (⟨b, hb⟩ | ⟨i, rfl⟩)
      exacts [(mem_fibre.1 ((hlab b x).1 hb)).1, (mem_fibre.1 ((hred i _).2 rfl)).1]
    · intro hx
      have hm : x ∈ fibre f (f ⟨x, hx⟩) := mem_fibre.2 ⟨hx, rfl⟩
      cases hj : f ⟨x, hx⟩ with
      | inl i => exact Or.inr ⟨i, ((hred i x).1 (hj ▸ hm)).symm⟩
      | inr b => exact Or.inl ⟨b, (hlab b x).2 (hj ▸ hm)⟩
  · rw [Decorated.allMarks, nodup_flatMap_blockList]
    exact ⟨fun b => (mem_markedTrees.1 (ht b)).2.2.1,
      fun x b b' h h' => ((hmark b x).1 h).symm.trans ((hmark b' x).1 h')⟩

private theorem Compat.unique {k n : ℕ} {D : NetMark k → Option (Fin k)}
    {f g : Fin n → Fin k ⊕ Option (Fin k)} {d : Decorated k} (hf : Compat D f d)
    (hg : Compat D g d) : f = g := by
  refine eq_of_fibre fun j => ?_
  rcases j with i | b
  · rw [hf.1 i, hg.1 i]
  · rw [← (mem_markedTrees.1 (hf.2 b)).2.1, (mem_markedTrees.1 (hg.2 b)).2.1]

private theorem exists_compat {k n : ℕ} {D : NetMark k → Option (Fin k)} {d : Decorated k}
    (h : d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)) :
    ∃ f : Fin n → Fin k ⊕ Option (Fin k), Compat D f d := by
  obtain ⟨⟨hnd, hrange, hmnd, -, hcan⟩, hpl, hav⟩ := h
  have hmem (x : ℕ) : x ∈ d.allLabels ↔ x < n := by
    rw [← List.mem_toFinset, hrange, Finset.mem_range]
  rw [Decorated.allLabels, List.nodup_append, nodup_flatMap_blockList] at hnd
  obtain ⟨⟨hbnd, hbdisj⟩, hrnd, hsep⟩ := hnd
  have hinj : Function.Injective d.red := fun i i' h =>
    List.inj_on_of_nodup_map hrnd (List.mem_finRange i) (List.mem_finRange i') h
  have hsep' (b : Option (Fin k)) (i : Fin k) : d.red i ∉ (d.block b).labels := fun hb =>
    hsep _ (List.mem_flatMap.2 ⟨b, mem_blockList b, hb⟩) _
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩) rfl
  have hex (x : Fin n) : ∃ j : Fin k ⊕ Option (Fin k),
      Sum.elim (fun i => d.red i = x.1) (fun b => x.1 ∈ (d.block b).labels) j := by
    rcases (mem_allLabels d x).1 ((hmem x).2 x.2) with ⟨b, hb⟩ | ⟨i, hi⟩
    exacts [⟨.inr b, hb⟩, ⟨.inl i, hi⟩]
  choose f hf using hex
  refine ⟨f, fun i => ?_, fun b => ?_⟩
  · ext y
    rw [mem_fibre, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hfy⟩
      have := hf ⟨y, hy⟩
      simp only [hfy, Sum.elim_inl] at this
      exact this.symm
    · rintro rfl
      have hy : d.red i < n := (hmem _).1 ((mem_allLabels d _).2 (Or.inr ⟨i, rfl⟩))
      refine ⟨hy, ?_⟩
      have := hf ⟨d.red i, hy⟩
      cases hj : f ⟨d.red i, hy⟩ with
      | inl i' =>
        simp only [hj, Sum.elim_inl] at this
        exact congrArg _ (hinj this)
      | inr b =>
        simp only [hj, Sum.elim_inr] at this
        exact absurd this (hsep' b i)
  · rw [mem_markedTrees]
    rw [Decorated.allMarks, nodup_flatMap_blockList] at hmnd
    refine ⟨hbnd b, ?_, hmnd.1 b, ?_, hcan b, hav b⟩
    · ext y
      rw [List.mem_toFinset, mem_fibre]
      constructor
      · intro hy
        have hy' : y < n := (hmem y).1 ((mem_allLabels d y).2 (Or.inl ⟨b, hy⟩))
        refine ⟨hy', ?_⟩
        have := hf ⟨y, hy'⟩
        cases hj : f ⟨y, hy'⟩ with
        | inl i =>
          simp only [hj, Sum.elim_inl] at this
          exact absurd (this ▸ hy) (hsep' b i)
        | inr b' =>
          simp only [hj, Sum.elim_inr] at this
          exact congrArg _ (hbdisj y b' b this hy)
      · rintro ⟨hy, hfy⟩
        have := hf ⟨y, hy⟩
        simpa only [hfy, Sum.elim_inr] using this
    · ext x
      rw [List.mem_toFinset, hpl]
      simp [placedIn]

-- For a fixed labelling the compatible tuples are tuples of reticulation labels and trees.
private def compatEquiv {k n : ℕ} (D : NetMark k → Option (Fin k))
    (f : Fin n → Fin k ⊕ Option (Fin k)) :
    {d : Decorated k // Compat D f d} ≃
      (∀ i, {v : ℕ // fibre f (.inl i) = {v}}) ×
        ∀ b, markedTrees (forbidden D) (placedIn D b) (fibre f (.inr b)) where
  toFun d := (fun i => ⟨d.1.red i, d.2.1 i⟩, fun b => ⟨d.1.block b, d.2.2 b⟩)
  invFun p := ⟨⟨fun b => (p.2 b).1, fun i => (p.1 i).1⟩, fun i => (p.1 i).2, fun b => (p.2 b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_singletonLabel (S : Finset ℕ) :
    Nat.card {v : ℕ // S = {v}} = if S.card = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b =>
      Subtype.ext (Finset.singleton_injective (a.2.symm.trans b.2))⟩, ⟨⟨v, hv⟩⟩⟩
  · have : IsEmpty {v : ℕ // S = {v}} := ⟨fun ⟨v, hv⟩ => h (hv ▸ Finset.card_singleton v)⟩
    exact Nat.card_of_isEmpty

-- The weights of the factors: one way to put a reticulation label on a singleton, and the
-- trees of each block.
private noncomputable def blockWeight {k : ℕ} (D : NetMark k → Option (Fin k)) :
    Fin k ⊕ Option (Fin k) → ℕ → ℕ :=
  Sum.elim (fun _ m => if m = 1 then 1 else 0)
    fun b m => markedTreeCount (forbidden D) (placedIn D b) m

private theorem card_placedBy (k n : ℕ) (D : NetMark k → Option (Fin k)) :
    Nat.card {d : Decorated k //
        d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)} =
      tupleCount (blockWeight D) (Fin n) := by
  have hfin (f : Fin n → Fin k ⊕ Option (Fin k)) : Finite {d // Compat D f d} := by
    have (i : Fin k) : Subsingleton {v : ℕ // fibre f (.inl i) = {v}} :=
      ⟨fun a b => Subtype.ext (Finset.singleton_injective (a.2.symm.trans b.2))⟩
    have (b : Option (Fin k)) := (markedTrees_finite (forbidden D) (placedIn D b)
      (fibre f (.inr b))).to_subtype
    exact Finite.of_equiv _ (compatEquiv D f).symm
  calc Nat.card {d : Decorated k //
        d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)}
      = Nat.card {p : (Fin n → Fin k ⊕ Option (Fin k)) × Decorated k // Compat D p.1 p.2} := by
        refine (Nat.card_congr (Equiv.ofBijective (fun p => ⟨p.1.2, p.2.spec⟩) ⟨?_, ?_⟩)).symm
        · rintro ⟨⟨f, d⟩, h⟩ ⟨⟨g, e⟩, h'⟩ heq
          obtain rfl : d = e := congrArg Subtype.val heq
          obtain rfl : f = g := h.unique h'
          rfl
        · rintro ⟨d, hd⟩
          obtain ⟨f, hf⟩ := exists_compat hd
          exact ⟨⟨(f, d), hf⟩, rfl⟩
    _ = ∑ f : Fin n → Fin k ⊕ Option (Fin k), Nat.card {d // Compat D f d} := by
        rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun f d => Compat D f d),
          Nat.card_sigma]
    _ = tupleCount (blockWeight D) (Fin n) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Nat.card_congr (compatEquiv D f), Nat.card_prod, Nat.card_pi, Nat.card_pi,
          Fintype.prod_sum_type]
        congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_
        · rw [card_singletonLabel, card_fibre]
          rfl
        · rw [card_markedTrees, card_fibre]
          rfl

-- For a fixed placement the tuples are a labelled product of `k` reticulations and the
-- `k + 1` blocks.
theorem egf_placedBy (k : ℕ) (D : NetMark k → Option (Fin k)) :
    PowerSeries.mk (fun n => (Nat.card {d : Decorated k //
        d.WF n ∧ d.PlacedBy D ∧ ∀ b, (d.block b).Avoids (forbidden D)} : ℚ) / n.factorial) =
      PowerSeries.X ^ k * ∏ b : Option (Fin k), markedTreeEGF (forbidden D) (placedIn D b) := by
  simp only [card_placedBy, egf_tupleCount, Fintype.prod_sum_type, blockWeight, Sum.elim_inl,
    Sum.elim_inr]
  congr 1
  rw [Finset.prod_congr rfl fun i _ => (?_ : _ = PowerSeries.X), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ext m
  rcases m with _ | _ | m <;> simp [PowerSeries.coeff_X]

end Interface

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
