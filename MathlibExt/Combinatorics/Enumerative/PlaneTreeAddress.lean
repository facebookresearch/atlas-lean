/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Max

/-!
# Addresses of the nodes of a planar binary tree

A node of a planar rooted binary tree (`PlaneTree`) is addressed by its path from the root, a list
of directions (`false` for the left child, `true` for the right child). This file gives the subtree
at an address and the finite sets of addresses of the nodes, internal nodes and leaves, with their
basic properties: the parent of a non-root node is internal, its children are nodes, a proper
prefix of a node is an internal node, a leaf has no proper descendant, every node has a leaf below
it, the ancestors of an internal node are the nodes above all the leaves below it, and a tree has
one internal node fewer than leaves (`PlaneTree.card_internalNodes`). The
internal nodes form a finite partial order under descent (`PlaneTree.InternalNode`), in which the
root of a tree with at least two leaves is the greatest element.

The same addresses serve for Mathlib's binary trees (`BinaryTree`, whose leaves are `nil`):
`nodeAddrs`, `internalAddrs` and `leafAddrs`. A planar tree and its unlabelled shape as a binary
tree (`PlaneTree.shape`) have the same addresses (`PlaneTree.nodeAddrs_shape`,
`PlaneTree.internalAddrs_shape`, `PlaneTree.leafAddrs_shape`).

## Main definitions

* `PlaneTree.subtreeAt`: the subtree at an address.
* `PlaneTree.nodes`, `PlaneTree.internalNodes`, `PlaneTree.leafNodes`: the addresses of the nodes,
  internal nodes and leaves.
* `PlaneTree.InternalNode`, `PlaneTree.NonRootNode`: the internal nodes, and those other than the
  root, ordered by descent.
* `PlaneTree.shape`: the unlabelled shape of a planar tree as a `BinaryTree Unit`.
* `nodeAddrs`, `internalAddrs`, `leafAddrs`: the addresses of the nodes, internal nodes and leaves
  of a `BinaryTree`.
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

open List

variable {α : Type*}

/-! ### Addresses of the nodes of a tree -/

/-- **The subtree at an address.** Let $t$ be a planar rooted binary tree. A node of $t$ is
addressed by its path from the root, a list of directions (`false` for the left child, `true` for
the right child). This is the subtree of $t$ rooted at the node with address $p$, or nothing when
$t$ has no node with address $p$. -/
def subtreeAt : PlaneTree α → List Bool → Option (PlaneTree α)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node l _, false :: p => subtreeAt l p
  | .node _ r, true :: p => subtreeAt r p

/-- **The nodes of a tree.** Let $t$ be a planar rooted binary tree. This is the finite set of
addresses of its nodes (paths from the root, `false` for left and `true` for right). -/
def nodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => {[]}
  | .node l r => insert [] ((nodes l).image (false :: ·) ∪ (nodes r).image (true :: ·))

/-- **The internal nodes of a tree.** Let $t$ be a planar rooted binary tree. This is the finite
set of addresses of its internal nodes, those with two children. -/
def internalNodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => ∅
  | .node l r =>
    insert [] ((internalNodes l).image (false :: ·) ∪ (internalNodes r).image (true :: ·))

/-- **The leaves of a tree.** Let $t$ be a planar rooted binary tree. This is the finite set of
addresses of its leaves. -/
def leafNodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => {[]}
  | .node l r => (leafNodes l).image (false :: ·) ∪ (leafNodes r).image (true :: ·)

theorem mem_nodes_iff : ∀ {t : PlaneTree α} {p : List Bool}, p ∈ nodes t ↔ (subtreeAt t p).isSome
  | .leaf _, [] => by simp [nodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [nodes, subtreeAt]
  | .node l r, [] => by simp [nodes, subtreeAt]
  | .node l r, false :: p => by simp [nodes, subtreeAt, mem_nodes_iff]
  | .node l r, true :: p => by simp [nodes, subtreeAt, mem_nodes_iff]

theorem mem_internalNodes_iff : ∀ {t : PlaneTree α} {p : List Bool},
    p ∈ internalNodes t ↔ ∃ l r, subtreeAt t p = some (.node l r)
  | .leaf _, [] => by simp [internalNodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [internalNodes, subtreeAt]
  | .node l r, [] => by simp [internalNodes, subtreeAt]
  | .node l r, false :: p => by simp [internalNodes, subtreeAt, mem_internalNodes_iff]
  | .node l r, true :: p => by simp [internalNodes, subtreeAt, mem_internalNodes_iff]

theorem mem_leafNodes_iff : ∀ {t : PlaneTree α} {p : List Bool},
    p ∈ leafNodes t ↔ ∃ a, subtreeAt t p = some (.leaf a)
  | .leaf _, [] => by simp [leafNodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [leafNodes, subtreeAt]
  | .node l r, [] => by simp [leafNodes, subtreeAt]
  | .node l r, false :: p => by simp [leafNodes, subtreeAt, mem_leafNodes_iff]
  | .node l r, true :: p => by simp [leafNodes, subtreeAt, mem_leafNodes_iff]

theorem subtreeAt_append : ∀ (t : PlaneTree α) (p q : List Bool),
    subtreeAt t (p ++ q) = (subtreeAt t p).bind fun s => subtreeAt s q
  | .leaf _, [], _ => rfl
  | .node _ _, [], _ => rfl
  | .leaf _, _ :: _, _ => rfl
  | .node l _, false :: p, q => subtreeAt_append l p q
  | .node _ r, true :: p, q => subtreeAt_append r p q


section Addresses

variable {t : PlaneTree α} {p q : List Bool}

theorem mem_nodes_iff_or : p ∈ nodes t ↔ p ∈ internalNodes t ∨ p ∈ leafNodes t := by
  rw [mem_nodes_iff, mem_internalNodes_iff, mem_leafNodes_iff]
  cases subtreeAt t p with
  | none => simp
  | some s => cases s <;> simp

theorem mem_nodes_of_mem_internalNodes (h : p ∈ internalNodes t) : p ∈ nodes t :=
  mem_nodes_iff_or.2 (Or.inl h)

theorem mem_nodes_of_mem_leafNodes (h : p ∈ leafNodes t) : p ∈ nodes t :=
  mem_nodes_iff_or.2 (Or.inr h)

theorem notMem_leafNodes_of_mem_internalNodes (h : p ∈ internalNodes t) : p ∉ leafNodes t := by
  obtain ⟨l, r, h⟩ := mem_internalNodes_iff.1 h
  rw [mem_leafNodes_iff]
  rintro ⟨a, ha⟩
  rw [h] at ha
  cases ha

theorem append_singleton_mem_nodes (h : p ∈ internalNodes t) (b : Bool) : p ++ [b] ∈ nodes t := by
  obtain ⟨l, r, h⟩ := mem_internalNodes_iff.1 h
  rw [mem_nodes_iff, subtreeAt_append, h]
  cases b <;> cases l <;> cases r <;> rfl

theorem mem_internalNodes_of_append_cons_mem_nodes {b : Bool} (h : p ++ b :: q ∈ nodes t) :
    p ∈ internalNodes t := by
  rw [mem_nodes_iff, subtreeAt_append] at h
  rw [mem_internalNodes_iff]
  cases hs : subtreeAt t p with
  | none => simp [hs] at h
  | some s =>
    cases s with
    | leaf a => simp [hs, subtreeAt] at h
    | node l r => exact ⟨l, r, rfl⟩

theorem dropLast_mem_internalNodes (h : p ∈ nodes t) (hp : p ≠ []) :
    p.dropLast ∈ internalNodes t := by
  rw [← dropLast_append_getLast hp] at h
  exact mem_internalNodes_of_append_cons_mem_nodes h

theorem mem_nodes_of_prefix (h : q ∈ nodes t) (hpq : p <+: q) : p ∈ nodes t := by
  obtain ⟨r, rfl⟩ := hpq
  rw [mem_nodes_iff, subtreeAt_append] at h
  rw [mem_nodes_iff]
  cases hs : subtreeAt t p <;> simp_all

theorem mem_internalNodes_of_prefix_of_ne (h : q ∈ nodes t) (hpq : p <+: q) (hne : p ≠ q) :
    p ∈ internalNodes t := by
  obtain ⟨r, rfl⟩ := hpq
  cases r with
  | nil => simp at hne
  | cons b r => exact mem_internalNodes_of_append_cons_mem_nodes h

theorem eq_of_mem_leafNodes_of_prefix (hp : p ∈ leafNodes t) (hq : q ∈ nodes t)
    (hpq : p <+: q) : p = q := by
  by_contra hne
  exact notMem_leafNodes_of_mem_internalNodes (mem_internalNodes_of_prefix_of_ne hq hpq hne) hp

theorem nil_mem_internalNodes_node (l r : PlaneTree α) : [] ∈ internalNodes (.node l r) := by
  simp [internalNodes]

theorem nil_notMem_leafNodes_node (l r : PlaneTree α) : [] ∉ leafNodes (.node l r) := by
  simp [leafNodes]

theorem singleton_mem_nodes_node (l r : PlaneTree α) (b : Bool) : [b] ∈ nodes (.node l r) :=
  append_singleton_mem_nodes (p := []) (nil_mem_internalNodes_node l r) b

-- The non-root internal nodes of `node l r` are the internal nodes of `l` and those of `r`.
theorem cons_mem_internalNodes_node_false {l r : PlaneTree α} :
    false :: p ∈ internalNodes (.node l r) ↔ p ∈ internalNodes l := by
  simp [internalNodes]

theorem cons_mem_internalNodes_node_true {l r : PlaneTree α} :
    true :: p ∈ internalNodes (.node l r) ↔ p ∈ internalNodes r := by
  simp [internalNodes]

-- A tree has one internal node fewer than leaves.
theorem card_internalNodes : ∀ t : PlaneTree α, (internalNodes t).card = t.leaves.card - 1
  | .leaf _ => rfl
  | .node l r => by
    have hl := card_internalNodes l
    have hr := card_internalNodes r
    have hl1 := Multiset.card_pos.2 (leaves_ne_zero l)
    have hr1 := Multiset.card_pos.2 (leaves_ne_zero r)
    have hdisj : Disjoint ((internalNodes l).image (false :: ·))
        ((internalNodes r).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, -, h⟩ := Finset.mem_image.1 hy
      simp at h
    rw [internalNodes, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ cons_injective,
      Finset.card_image_of_injective _ cons_injective, hl, hr]
    simp only [leaves, Multiset.card_add]
    omega

/-- **Every node has a leaf below it.** Let $t$ be a planar rooted binary tree and $p$ the address
of a node of $t$. Then some leaf of $t$ descends from that node or is that node: its address has
$p$ as a prefix. -/
theorem exists_mem_leafNodes_of_mem_nodes (h : p ∈ nodes t) : ∃ x ∈ leafNodes t, p <+: x := by
  have hleaf : ∀ s : PlaneTree α, ∃ q a, subtreeAt s q = some (.leaf a) := by
    intro s
    induction s with
    | leaf a => exact ⟨[], a, rfl⟩
    | node l r ih _ =>
      obtain ⟨q, a, hq⟩ := ih
      exact ⟨false :: q, a, hq⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_nodes_iff.1 h)
  obtain ⟨q, a, hq⟩ := hleaf s
  exact ⟨p ++ q, mem_leafNodes_iff.2 ⟨a, by rw [subtreeAt_append, hs]; exact hq⟩,
    prefix_append p q⟩

/-- **The leaves below an internal node determine its ancestors.** Let $t$ be a planar rooted
binary tree, $k$ the address of an internal node of $t$ and $v$ an address. Every leaf of $t$ that
descends from the node $k$ also descends from the node $v$ (or is it) if and only if $v$ is a
prefix of $k$, that is, the node $v$ is $k$ or one of its ancestors: below $k$ there are leaves on
both sides, so no node strictly below $k$ has all of them below it. -/
theorem forall_leafNodes_prefix_iff {k v : List Bool} (hk : k ∈ internalNodes t) :
    (∀ x ∈ leafNodes t, k <+: x → v <+: x) ↔ v <+: k := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀, hkx₀⟩ :=
      exists_mem_leafNodes_of_mem_nodes (append_singleton_mem_nodes hk false)
    obtain ⟨x₁, hx₁, hkx₁⟩ :=
      exists_mem_leafNodes_of_mem_nodes (append_singleton_mem_nodes hk true)
    have hv₀ := h x₀ hx₀ ((prefix_append k [false]).trans hkx₀)
    have hv₁ := h x₁ hx₁ ((prefix_append k [true]).trans hkx₁)
    by_contra hvk
    have hlen : k.length < v.length := by
      by_contra hlt
      exact hvk (prefix_of_prefix_length_le hv₀ ((prefix_append k [false]).trans hkx₀)
        (by omega))
    have e₀ := hv₀.getElem hlen
    have e₁ := hv₁.getElem hlen
    have f₀ := hkx₀.getElem (show k.length < (k ++ [false]).length by simp)
    have f₁ := hkx₁.getElem (show k.length < (k ++ [true]).length by simp)
    simp only [getElem_append_right (le_refl _), Nat.sub_self, getElem_cons_zero] at f₀ f₁
    rw [← e₀] at f₀
    rw [← e₁] at f₁
    exact absurd (f₀.trans f₁.symm) (by decide)
  · intro hvk x _ hkx
    exact hvk.trans hkx

end Addresses

/-! ### Internal nodes ordered by descent -/

/-- **The internal nodes of a tree, ordered by descent.** Let $t$ be a planar rooted binary tree.
This is the type of its internal nodes, given by their addresses, with $u \le v$ when $u$ is a
descendant of $v$ or $u = v$, that is, when the address of $v$ is a prefix of the address of
$u$. -/
structure InternalNode (t : PlaneTree α) where
  /-- The address of the internal node. -/
  addr : List Bool
  /-- The address is that of an internal node of `t`. -/
  mem : addr ∈ internalNodes t
  deriving DecidableEq

namespace InternalNode

variable {t : PlaneTree α}

theorem ext {u v : InternalNode t} (h : u.1 = v.1) : u = v := by
  cases u
  cases v
  subst h
  rfl

/-- **Internal nodes as addresses.** Let $t$ be a planar rooted binary tree. Taking addresses
identifies its internal nodes with the elements of the finite set of addresses of internal nodes
of $t$. -/
def equivSubtype : InternalNode t ≃ {u // u ∈ internalNodes t} where
  toFun u := ⟨u.1, u.2⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : PartialOrder (InternalNode t) where
  le u v := v.1 <+: u.1
  le_refl u := prefix_refl u.1
  le_trans _ _ _ huv hvw := hvw.trans huv
  le_antisymm u v huv hvu :=
    ext (hvu.eq_of_length (le_antisymm hvu.length_le huv.length_le))

instance : Fintype (InternalNode t) := Fintype.ofEquiv _ equivSubtype.symm

instance : DecidableLE (InternalNode t) := fun u v => inferInstanceAs (Decidable (v.1 <+: u.1))

instance : DecidableLT (InternalNode t) := decidableLTOfDecidableLE

theorem le_iff {u v : InternalNode t} : u ≤ v ↔ v.1 <+: u.1 :=
  Iff.rfl

end InternalNode

theorem card_internalNode (t : PlaneTree α) :
    Fintype.card (InternalNode t) = t.leaves.card - 1 := by
  rw [Fintype.card_congr InternalNode.equivSubtype, Fintype.card_coe, card_internalNodes]

/-- **The non-root internal nodes of a tree, ordered by descent.** Let $t$ be a planar rooted
binary tree. This is the type of its internal nodes other than the root, with $u \le v$ when $u$
is a descendant of $v$ or $u = v$. -/
abbrev NonRootNode (t : PlaneTree α) : Type := {u : InternalNode t // u.1 ≠ []}

theorem NonRootNode.le_iff {t : PlaneTree α} {u v : NonRootNode t} : u ≤ v ↔ v.1.1 <+: u.1.1 :=
  Iff.rfl

theorem NonRootNode.ext {t : PlaneTree α} {u v : NonRootNode t} (h : u.1.1 = v.1.1) : u = v :=
  Subtype.ext (InternalNode.ext h)

/-- **The root as an internal node.** Let $l$ and $r$ be planar rooted binary trees. This is the
root of the tree with subtrees $l$ and $r$, an internal node with the empty address. -/
def InternalNode.root (l r : PlaneTree α) : InternalNode (.node l r) :=
  ⟨[], nil_mem_internalNodes_node l r⟩

theorem InternalNode.isTop_root (l r : PlaneTree α) : IsTop (InternalNode.root l r) :=
  fun _ => nil_prefix

theorem InternalNode.ne_nil_iff_ne_root {l r : PlaneTree α} (u : InternalNode (.node l r)) :
    u.1 ≠ [] ↔ u ≠ InternalNode.root l r :=
  ⟨fun h hu => h (hu ▸ rfl), fun h hu => h (InternalNode.ext hu)⟩

/-! ### Shapes as binary trees -/

/-- **The shape of a planar binary tree as a binary tree.** Let $t$ be a planar rooted binary tree.
This is its unlabelled shape as a binary tree of Mathlib (`BinaryTree Unit`, whose leaves are
`nil`): a leaf becomes `nil`, and a node with subtrees $l$ and $r$ a node with the shapes of $l$
and $r$, in this order. -/
def shape : PlaneTree α → BinaryTree Unit
  | .leaf _ => .nil
  | .node l r => .node () (shape l) (shape r)

end MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

/-! ### Addresses in binary trees -/

namespace MathlibExt.Biology.PopulationGenetics.CoalescentHistories

variable {α : Type*}

/-- The nodes of a rooted binary tree, each given by its **address**: the path from the root,
with `false` for a step to the left child and `true` for a step to the right child. A node `v`
descends from a node `u` (or is `u`) exactly when `u` is a prefix of `v`. -/
def nodeAddrs : BinaryTree α → Finset (List Bool)
  | .nil => {[]}
  | .node _ l r => insert [] ((nodeAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (nodeAddrs r).map ⟨List.cons true, List.cons_injective⟩)

/-- The addresses of the internal nodes of a rooted binary tree. -/
def internalAddrs : BinaryTree α → Finset (List Bool)
  | .nil => ∅
  | .node _ l r => insert [] ((internalAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (internalAddrs r).map ⟨List.cons true, List.cons_injective⟩)

/-- The addresses of the leaves of a rooted binary tree. -/
def leafAddrs : BinaryTree α → Finset (List Bool)
  | .nil => {[]}
  | .node _ l r => (leafAddrs l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (leafAddrs r).map ⟨List.cons true, List.cons_injective⟩

end MathlibExt.Biology.PopulationGenetics.CoalescentHistories

namespace MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

open MathlibExt.Biology.PopulationGenetics.CoalescentHistories

variable {α : Type*}

/-- **Addresses of the shape.** For every planar rooted binary tree $t$, the nodes of its shape
as a binary tree (`nodeAddrs`) have the same addresses as the nodes of $t$. -/
theorem nodeAddrs_shape : ∀ t : PlaneTree α, nodeAddrs t.shape = t.nodes
  | .leaf _ => rfl
  | .node l r => by
    simp only [shape, nodeAddrs, nodes, nodeAddrs_shape l, nodeAddrs_shape r, Finset.map_eq_image,
      Function.Embedding.coeFn_mk]

/-- **Internal addresses of the shape.** For every planar rooted binary tree $t$, the internal
nodes of its shape as a binary tree (`internalAddrs`) have the same addresses as the internal
nodes of $t$. -/
theorem internalAddrs_shape : ∀ t : PlaneTree α, internalAddrs t.shape = t.internalNodes
  | .leaf _ => rfl
  | .node l r => by
    simp only [shape, internalAddrs, internalNodes, internalAddrs_shape l, internalAddrs_shape r,
      Finset.map_eq_image, Function.Embedding.coeFn_mk]

/-- **Leaf addresses of the shape.** For every planar rooted binary tree $t$, the leaves of its
shape as a binary tree (`leafAddrs`) have the same addresses as the leaves of $t$. -/
theorem leafAddrs_shape : ∀ t : PlaneTree α, leafAddrs t.shape = t.leafNodes
  | .leaf _ => rfl
  | .node l r => by
    simp only [shape, leafAddrs, leafNodes, leafAddrs_shape l, leafAddrs_shape r,
      Finset.map_eq_image, Function.Embedding.coeFn_mk]

end MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
