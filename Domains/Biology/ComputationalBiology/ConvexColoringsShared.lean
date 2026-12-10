/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Partition.Finpartition

/-!
# Convex colorings of the leaves of a planar binary tree

The vertices (`Vert`), root (`rootOf`), adjacency (`Adj`), paths and connected vertex sets of a
planar binary tree, its leaf labels (`leafFinset`, `leafVert`), convex partitions of the leaf set,
and the counts `convexColoringCount` and `convexColoringTotal` of convex colorings. They were moved
unchanged out of `WantedExt/Biology/ComputationalBiology/ConvexColoringsWanted.lean`, so that proved
libraries can use them.

Sources: N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
arXiv:1602.02841 (2016), doi:10.48550/arXiv.1602.02841, Theorem 1 (Section 2.1); published
version: Lecture Notes in Computer Science 9797 (2016), 560-572,
doi:10.1007/978-3-319-42634-1_45. M. Steel, "The complexity of reconstructing trees from
qualitative characters and subtrees", Journal of Classification 9 (1992), 91-116, Proposition 1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type} [DecidableEq α]

/-- The vertices of a planar tree: a leaf is a single vertex, and an internal vertex carries a
root together with the vertices of its two subtrees. -/
def Vert : PlaneTree α → Type _
  | .leaf _ => Unit
  | .node l r => Unit ⊕ Vert l ⊕ Vert r

/-- The root vertex of a planar tree. -/
def rootOf : (t : PlaneTree α) → Vert t
  | .leaf _ => ()
  | .node _ _ => .inl ()

/-- Adjacency of vertices of a planar tree: the root is adjacent to the roots of its two
subtrees, and vertices within a subtree keep the adjacency of that subtree. -/
def Adj : (t : PlaneTree α) → Vert t → Vert t → Prop
  | .leaf _, _, _ => False
  | .node l _, .inl _, .inr (.inl v) => v = rootOf l
  | .node l _, .inr (.inl v), .inl _ => v = rootOf l
  | .node _ r, .inl _, .inr (.inr w) => w = rootOf r
  | .node _ r, .inr (.inr w), .inl _ => w = rootOf r
  | .node l _, .inr (.inl v), .inr (.inl v') => Adj l v v'
  | .node _ r, .inr (.inr w), .inr (.inr w') => Adj r w w'
  | .node _ _, .inl _, .inl _ => False
  | .node _ _, .inr (.inl _), .inr (.inr _) => False
  | .node _ _, .inr (.inr _), .inr (.inl _) => False

/-- Paths within a vertex set: the trivial path at a vertex of the set, extended by adjacency
steps staying in the set. -/
inductive PathIn (t : PlaneTree α) (S : Finset (Vert t)) : Vert t → Vert t → Prop
  | refl (u : Vert t) (h : u ∈ S) : PathIn t S u u
  | step {u v w : Vert t} : PathIn t S u v → Adj t v w → w ∈ S → PathIn t S u w

/-- A vertex set is connected when any two of its vertices are joined by a path in it. -/
def IsConnectedSet (t : PlaneTree α) (S : Finset (Vert t)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, PathIn t S u v

/-- The set of leaf labels of a planar tree. -/
def leafFinset : PlaneTree α → Finset α
  | .leaf a => {a}
  | .node l r => leafFinset l ∪ leafFinset r

/-- The vertex carrying the leaf label `a` (leaf labels are assumed distinct; for a repeated
label, the leftmost leaf). -/
def leafVert : (t : PlaneTree α) → ∀ (a : α), a ∈ leafFinset t → Vert t
  | .leaf _, _, _ => ()
  | .node l r, a, h =>
      if hl : a ∈ leafFinset l then .inr (.inl (leafVert l a hl))
      else .inr (.inr (leafVert r a ((Finset.mem_union.mp h).resolve_left hl)))

/-- A partition of the leaf set is **convex** when each block extends to a connected vertex set,
with the extensions of distinct blocks pairwise disjoint: the coloring extends to some internal
vertices so that each color class induces a connected subgraph. -/
def IsConvexPartition (t : PlaneTree α) (F : Finpartition (leafFinset t)) : Prop :=
  ∃ S : (B : Finset α) → B ∈ F.parts → Finset (Vert t),
    (∀ B hB a ha, a ∈ B → leafVert t a ha ∈ S B hB) ∧
    (∀ B hB, IsConnectedSet t (S B hB)) ∧
    ∀ B hB B' hB', B ≠ B' → Disjoint (S B hB) (S B' hB')

open Classical in
/-- The number `p_k(T)` of convex `k`-colorings of the leaves: convex partitions into exactly
`k` nonempty blocks. -/
noncomputable def convexColoringCount (t : PlaneTree α) (k : ℕ) : ℕ :=
  Fintype.card {F : Finpartition (leafFinset t) // F.parts.card = k ∧ IsConvexPartition t F}

open Classical in
/-- The total number `p(T) = ∑_{k ≥ 1} p_k(T)` of convex colorings of the leaves. -/
noncomputable def convexColoringTotal (t : PlaneTree α) : ℕ :=
  ∑ k ∈ Finset.range ((leafFinset t).card + 1), convexColoringCount t k

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
