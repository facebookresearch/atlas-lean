/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
import Mathlib.Data.Fintype.Pi

/-!
# Matching coalescent histories

For a rooted binary species tree `t` and the gene tree with the same labeled topology, a
**matching coalescent history** (Degnan and Salter) maps each internal node `k` of `t` (a gene-tree
coalescence) to a branch of `t` such that (a) every leaf below `k` is below the branch `h k`, and
(b) when `k₂` descends from `k₁`, the branch `h k₂` descends from or coincides with `h k₁`.
Gene-tree probabilities under the multispecies coalescent are sums over such histories, and a
realization of the gene tree in the species tree, in the sense of ancestral configurations, is
such a history.

Species trees are given by their unlabelled shapes, Mathlib's `BinaryTree`, with nodes addressed
as in `MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress`; the branch of a node is the one
immediately above it, and the root's is the root branch. For a planar tree `t` (a `PlaneTree`),
the histories of its shape `t.shape` are read through the addresses of `t`: condition (a) says
that each internal node goes to the branch of itself or of one of its ancestors
(`MatchingCoalescentHistory.branch_prefix`), and `MatchingCoalescentHistory.prefixEquiv`
describes the histories in that form.

## Main definitions

* `MatchingCoalescentHistory t`, `numMatchingHistories t`: the matching coalescent histories of a
  rooted binary species tree, and their number.
* `MatchingCoalescentHistory.branch`, `MatchingCoalescentHistory.ofPrefix`,
  `MatchingCoalescentHistory.prefixEquiv`: for a planar tree, the branch of each internal node, as
  the address of the node at its lower end, and the histories as the maps that send each internal
  node to itself or an ancestor, monotonically down the tree.

## References

* J. H. Degnan and L. A. Salter, *Gene tree distributions under the coalescent process*,
  Evolution 59 (2005), 24–37.
* N. A. Rosenberg, *Counting coalescent histories*, J. Comput. Biol. 14 (2007), 360–377.
* F. Disanto and N. A. Rosenberg, *Coalescent histories for lodgepole species trees*,
  J. Comput. Biol. 22(10) (2015), 918–929; arXiv:1503.03560 (Section 2).
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.CoalescentHistories

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree
open List

variable {α : Type*}

/-- A **matching coalescent history** of a rooted binary species tree `t`, for the gene tree with
the same labeled topology: a map `h` from the internal nodes of `t` (the gene-tree coalescences)
to the branches of `t` such that
(a) every leaf that descends from an internal node `k` descends from the branch `h k`, and
(b) whenever `k₂` descends from (or is) `k₁`, the branch `h k₂` descends from or coincides with
`h k₁`.
Branches are indexed by nodes: the branch of a node is the one immediately above it, and the
root's branch is the root branch. A leaf or node at address `v` descends from the branch of the
node at address `u` exactly when `u` is a prefix of `v`. -/
def MatchingCoalescentHistory (t : BinaryTree α) : Type :=
  {h : internalAddrs t → nodeAddrs t //
    (∀ k : internalAddrs t, ∀ x ∈ leafAddrs t, k.1 <+: x → (h k).1 <+: x) ∧
      ∀ k₁ k₂ : internalAddrs t, k₁.1 <+: k₂.1 → (h k₁).1 <+: (h k₂).1}

instance (t : BinaryTree α) : Finite (MatchingCoalescentHistory t) := by
  unfold MatchingCoalescentHistory
  infer_instance

/-- The number of matching coalescent histories of a rooted binary species tree. -/
noncomputable def numMatchingHistories (t : BinaryTree α) : ℕ :=
  Nat.card (MatchingCoalescentHistory t)

namespace MatchingCoalescentHistory

variable {t : PlaneTree α}

theorem mem_internalAddrs_shape {p : List Bool} :
    p ∈ internalAddrs t.shape ↔ p ∈ t.internalNodes := by
  rw [internalAddrs_shape]

theorem mem_nodeAddrs_shape {p : List Bool} : p ∈ nodeAddrs t.shape ↔ p ∈ t.nodes := by
  rw [nodeAddrs_shape]

theorem mem_leafAddrs_shape {p : List Bool} : p ∈ leafAddrs t.shape ↔ p ∈ t.leafNodes := by
  rw [leafAddrs_shape]

/-- **The branch of an internal node.** Let $t$ be a planar rooted binary tree and $h$ a matching
coalescent history of its shape. For an internal node $u$ of $t$, this is the address of the node
at the lower end of the branch $h(u)$ on which $u$ is placed; the empty address names the root
branch. -/
def branch (h : MatchingCoalescentHistory t.shape) (u : internalNodes t) : List Bool :=
  (h.1 ⟨u.1, mem_internalAddrs_shape.2 u.2⟩).1

/-- In a matching coalescent history, each internal node is placed on its own branch or on the
branch of one of its ancestors. -/
theorem branch_prefix (h : MatchingCoalescentHistory t.shape) (u : internalNodes t) :
    h.branch u <+: u.1 :=
  (forall_leafNodes_prefix_iff u.2).1 fun x hx hux =>
    h.2.1 ⟨u.1, mem_internalAddrs_shape.2 u.2⟩ x (mem_leafAddrs_shape.2 hx) hux

theorem branch_mono (h : MatchingCoalescentHistory t.shape) (u v : internalNodes t)
    (huv : u.1 <+: v.1) : h.branch u <+: h.branch v :=
  h.2.2 _ _ huv

/-- The root of a tree is placed on the root branch. -/
theorem branch_nil (h : MatchingCoalescentHistory t.shape) (hr : [] ∈ internalNodes t) :
    h.branch ⟨[], hr⟩ = [] :=
  prefix_nil.1 (h.branch_prefix ⟨[], hr⟩)

/-- **A matching coalescent history from its branches.** Let $t$ be a planar rooted binary tree and
$b$ a map sending each internal node $u$ of $t$ to a prefix of its address (the node $u$ or one of
its ancestors), such that $b(u)$ is a prefix of $b(v)$ whenever $v$ descends from $u$. Placing
each internal node $u$ on the branch above the node $b(u)$ is a matching coalescent history of the
shape of $t$. -/
def ofPrefix (b : internalNodes t → List Bool) (hb : ∀ u, b u <+: u.1)
    (hmono : ∀ u v : internalNodes t, u.1 <+: v.1 → b u <+: b v) :
    MatchingCoalescentHistory t.shape :=
  ⟨fun k => ⟨b ⟨k.1, mem_internalAddrs_shape.1 k.2⟩, mem_nodeAddrs_shape.2
      (mem_nodes_of_prefix (mem_nodes_of_mem_internalNodes (mem_internalAddrs_shape.1 k.2))
        (hb _))⟩,
    fun _ _ _ hkx => (hb _).trans hkx, fun _ _ hk => hmono _ _ hk⟩

@[simp]
theorem branch_ofPrefix (b : internalNodes t → List Bool) (hb : ∀ u, b u <+: u.1)
    (hmono : ∀ u v : internalNodes t, u.1 <+: v.1 → b u <+: b v) :
    (ofPrefix b hb hmono).branch = b :=
  rfl

@[simp]
theorem ofPrefix_branch (h : MatchingCoalescentHistory t.shape) :
    ofPrefix h.branch h.branch_prefix h.branch_mono = h :=
  Subtype.ext (funext fun _ => Subtype.ext rfl)

/-- **Matching coalescent histories in prefix form.** Let $t$ be a planar rooted binary tree. The
matching coalescent histories of its shape correspond to the maps $b$ from the internal nodes of
$t$ to addresses such that $b(u)$ is a prefix of $u$ (each internal node goes to the branch of
itself or of an ancestor) and $b(u)$ is a prefix of $b(v)$ whenever $v$ descends from $u$; the
history places $u$ on the branch above the node $b(u)$. -/
def prefixEquiv (t : PlaneTree α) : MatchingCoalescentHistory t.shape ≃
    {b : internalNodes t → List Bool //
      (∀ u, b u <+: u.1) ∧ ∀ u v : internalNodes t, u.1 <+: v.1 → b u <+: b v} where
  toFun h := ⟨h.branch, h.branch_prefix, h.branch_mono⟩
  invFun b := ofPrefix b.1 b.2.1 b.2.2
  left_inv h := ofPrefix_branch h
  right_inv _ := rfl

end MatchingCoalescentHistory

end MathlibExt.Biology.PopulationGenetics.CoalescentHistories
