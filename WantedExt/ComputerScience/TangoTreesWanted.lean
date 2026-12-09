/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.PreferredPathsWanted
public import CSLibExt.Algorithms.Lean.DataStructures.RedBlackTree.Delete

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.TangoTrees

open PreferredPaths

abbrev RB := RedBlackTree.Tree

/-- **Subtree at an address (specification).** `IsSubtreeAt tree address sub` holds when `sub`
is the subtree reached from the root of `tree` by following `address`, `false` for a left edge
and `true` for a right edge; it is `.nil` once the address leaves the tree. This is a `Prop`
specification of subtree navigation; any computable function realizing it lives in the proved
library. -/
def IsSubtreeAt {n : Nat} : BinaryTree (Fin n) → List Bool → BinaryTree (Fin n) → Prop
  | tree, [], sub => sub = tree
  | .nil, _ :: _, sub => sub = .nil
  | .node _ left right, side :: rest, sub =>
      IsSubtreeAt (if side then right else left) rest sub

/-- **Address where a comparison search stops (specification).** `IsSearchAddress x tree address`
holds when `address` is the address of the node holding `x`, or of the empty slot where a
comparison search for `x` ends. This is a `Prop` specification of comparison search; any
computable function realizing it lives in the proved library. -/
def IsSearchAddress {n : Nat} (x : Fin n) : BinaryTree (Fin n) → List Bool → Prop
  | .nil, address => address = []
  | .node key left right, address =>
      if x < key then ∃ rest, IsSearchAddress x left rest ∧ address = false :: rest
      else if key < x then ∃ rest, IsSearchAddress x right rest ∧ address = true :: rest
      else address = []

/-- **Restriction of a binary tree to a key set (specification).** `IsRestrict keys tree result`
holds when `result` keeps each node of `tree` whose key is contained in the red-black tree
`keys`, with every subtree whose root key is not replaced by `.nil`. This is a `Prop`
specification of restriction; any computable function realizing it lives in the proved
library. -/
def IsRestrict {n : Nat} (keys : RB (Fin n)) :
    BinaryTree (Fin n) → BinaryTree (Fin n) → Prop
  | .nil, result => result = .nil
  | .node key left right, result =>
      if RedBlackTree.contains key keys then
        ∃ l r, IsRestrict keys left l ∧ IsRestrict keys right r ∧
          result = .node key l r
      else result = .nil

structure DepthCache where
  depth : Nat
  minimum : Nat
  maximum : Nat

structure Auxiliary (n : Nat) where
  path : List (List Bool)
  tree : RB (Fin n)
  cache : Fin n → DepthCache

/-- **Correctness of cached reference depths.** The empty auxiliary tree is correct. At a node
holding `key` with child subtrees `left` and `right`: both children are correct; every address
holding `key` in `P` has length equal to the cached depth of `key`; the cached `minimum` and
`maximum` of `key` bound the cached depth of every key in the whole subtree; and both bounds
are attained by some key in the subtree. -/
def CacheCorrect {n : Nat} (P : BinaryTree (Fin n)) (cache : Fin n → DepthCache) :
    RB (Fin n) → Prop
  | .empty => True
  | .node color left key right =>
      CacheCorrect P cache left ∧ CacheCorrect P cache right ∧
      (∀ address, P.get (addressIndex address) = some key →
        (cache key).depth = address.length) ∧
      (∀ x ∈ RedBlackTree.Tree.node color left key right,
        (cache key).minimum ≤ (cache x).depth ∧
        (cache x).depth ≤ (cache key).maximum) ∧
      (∃ x ∈ RedBlackTree.Tree.node color left key right, (cache x).depth = (cache key).minimum) ∧
      (∃ x ∈ RedBlackTree.Tree.node color left key right, (cache x).depth = (cache key).maximum)

structure State (n : Nat) where
  auxiliaries : List (Auxiliary n)
  linked : BinaryTree (Fin n)
  root : Auxiliary n → List Bool

/-- **Representation of reference paths by linked auxiliary trees.** The state `s` represents
the reference tree `P` when all of the following hold:
1. the linked tree is ordered;
2. every key occurs at exactly one address of the linked tree;
3. the auxiliary paths are pairwise distinct;
4. every occupied node of `P` lies on exactly one auxiliary path;
5. every auxiliary path is a nonempty duplicate-free chain of occupied nodes of `P`;
6. every auxiliary tree is a valid red-black tree holding exactly its path's keys, with correct
caches;
7. every auxiliary tree equals the restriction of the linked tree below its root, and the
component whose path starts at the root of `P` is rooted at the root of the linked tree;
8. every child component is rooted below its parent's root at the empty slot where comparison
searches for its keys leave the parent's tree. Clauses 7 and 8 are stated via the `Prop`
relations `IsSubtreeAt`, `IsRestrict` and `IsSearchAddress`. -/
def Represents {n : Nat} (P : BinaryTree (Fin n)) (s : State n) : Prop :=
  Ordered s.linked ∧
  (∀ key, ∃! address, s.linked.get (addressIndex address) = some key) ∧
  (s.auxiliaries.map Auxiliary.path).Nodup ∧
  (∀ address, (P.get (addressIndex address)).isSome →
    ∃! a, a ∈ s.auxiliaries ∧ address ∈ a.path) ∧
  (∀ a ∈ s.auxiliaries,
    a.path ≠ [] ∧ a.path.Nodup ∧
    (∀ address ∈ a.path, (P.get (addressIndex address)).isSome) ∧
    a.path.IsChain (fun address next => ∃ side : Bool, next = address ++ [side]) ∧
    RedBlackTree.Valid a.tree ∧ CacheCorrect P a.cache a.tree ∧
    (∀ key, key ∈ a.tree ↔
      ∃ address ∈ a.path, P.get (addressIndex address) = some key) ∧
    (∃ sub, IsSubtreeAt s.linked (s.root a) sub ∧
      IsRestrict a.tree sub (RedBlackTree.erase a.tree)) ∧
    (a.path.head? = some [] → s.root a = [])) ∧
  (∀ a ∈ s.auxiliaries, ∀ b ∈ s.auxiliaries, ∀ parent ∈ a.path, ∀ side : Bool,
    b.path.head? = some (parent ++ [side]) → a ≠ b →
    ∀ key ∈ b.tree, ∀ addr,
      IsSearchAddress key (RedBlackTree.erase a.tree) addr →
      (∃ sub, IsSubtreeAt (RedBlackTree.erase a.tree) addr sub ∧ sub = .nil) ∧
      s.root b = s.root a ++ addr)

def RepresentsHistory {n : Nat} (P : BinaryTree (Fin n)) (history : List (Fin n))
    (s : State n) : Prop :=
  Represents P s ∧
  (∀ path, IsPreferredPath P history path ↔ path ∈ s.auxiliaries.map Auxiliary.path)

/-- **Balanced red-black split and concatenate.** `split` and `concatenate` are balanced
red-black operations specified by their inorder traversals: `split_correct` says that splitting
a valid tree at `pivot` yields two valid trees, the first holding the keys below `pivot` (plus
`pivot` itself when `inclusive`) and the second holding the rest; `concatenate_correct` says
that concatenating valid `left` and `right` trees with every key of `left` below every key of
`right` yields a valid tree whose inorder traversal is that of `RedBlackTree.join left right`. -/
structure Primitives (n : Nat) where
  split : Bool → Fin n → RB (Fin n) → RB (Fin n) × RB (Fin n)
  concatenate : RB (Fin n) → RB (Fin n) → RB (Fin n)
  split_correct : ∀ inclusive pivot tree, RedBlackTree.Valid tree →
    let result := split inclusive pivot tree
    RedBlackTree.Valid result.1 ∧ RedBlackTree.Valid result.2 ∧
    RedBlackTree.inorder result.1 = (RedBlackTree.inorder tree).filter
      (fun key => decide (key < pivot ∨ (inclusive = true ∧ key = pivot))) ∧
    RedBlackTree.inorder result.2 = (RedBlackTree.inorder tree).filter
      (fun key => decide (¬(key < pivot ∨ (inclusive = true ∧ key = pivot))))
  concatenate_correct : ∀ left right,
    RedBlackTree.Valid left → RedBlackTree.Valid right →
    (∀ x ∈ left, ∀ y ∈ right, x < y) →
    RedBlackTree.Valid (concatenate left right) ∧
    RedBlackTree.inorder (concatenate left right) =
      RedBlackTree.inorder (RedBlackTree.join left right)

/-- **Cutting an auxiliary tree at a reference depth.** `upper` keeps the path nodes of `a` at
depth at most `depth` and `lower` keeps those strictly deeper; their trees hold exactly the keys
of `a` whose cached depths satisfy the same bounds, and both trees are valid. Either lower's path
is empty (`lower.path = []`), with `upper.tree = a.tree` and `lower.tree = .empty`, or there are
keys `lo` and `hi` of `lower.tree` bounding all its keys, so they are its least and greatest keys,
such that splitting `a.tree` below `lo` and then at-or-below `hi` isolates `lower.tree`, and
`upper.tree` concatenates the two sides. -/
def DepthCut {n : Nat} (ops : Primitives n) (a upper lower : Auxiliary n)
    (depth : Nat) : Prop :=
  upper.path = a.path.filter (fun address => address.length ≤ depth) ∧
  lower.path = a.path.filter (fun address => depth < address.length) ∧
  (∀ key, key ∈ upper.tree ↔ key ∈ a.tree ∧ (a.cache key).depth ≤ depth) ∧
  (∀ key, key ∈ lower.tree ↔ key ∈ a.tree ∧ depth < (a.cache key).depth) ∧
  RedBlackTree.Valid upper.tree ∧ RedBlackTree.Valid lower.tree ∧
  ((lower.path = [] ∧ upper.tree = a.tree ∧ lower.tree = .empty) ∨
    ∃ lo hi left middle right,
      lo ∈ lower.tree ∧ hi ∈ lower.tree ∧
      (∀ key ∈ lower.tree, lo ≤ key ∧ key ≤ hi) ∧
      ops.split false lo a.tree = (left, middle) ∧
      ops.split true hi middle = (lower.tree, right) ∧
      upper.tree = ops.concatenate left right)

/-- **Joining an upper and a lower auxiliary path.** The result path is `upper.path` followed by
`lower.path`. There are keys `lo` and `hi` of `lower.tree` bounding all its keys, so they are its
least and greatest keys (hence `lower.tree` is nonempty), such that splitting `upper.tree` below
`lo` and then at-or-below `hi` yields an empty middle piece, and the result tree concatenates the
left piece, `lower.tree` and the right piece. -/
def PathJoin {n : Nat} (ops : Primitives n) (upper lower result : Auxiliary n) : Prop :=
  result.path = upper.path ++ lower.path ∧
  ∃ lo hi left middle right,
    lo ∈ lower.tree ∧ hi ∈ lower.tree ∧
    (∀ key ∈ lower.tree, lo ≤ key ∧ key ≤ hi) ∧
    ops.split false lo upper.tree = (left, middle) ∧
    ops.split true hi middle = (.empty, right) ∧
    result.tree = ops.concatenate (ops.concatenate left lower.tree) right

/-- **Cut-and-optional-join transition of the tango state.** Both states represent `P`,
parameterized by a supplied child address `child`. The component `a` of the old state containing
`parent` is cut at the depth of `parent` into `upper` and `lower` with correct caches; the detached
suffix is `lower` unless its path is empty. With `child = none`, the new state replaces `a` by
`upper` and the detached suffix. With `child = some address`, the old component `b` starting there
joins `upper` into `result`, and the new state replaces `a` and `b` by `result` and the detached
suffix. It does not itself require a preferred child to change, nor `child` to be an immediate or
preferred child of `parent`; `AccessExecution` supplies the new preferred child, and
`TangoTree.access_correct` separately requires exactly the changed parents. -/
def Switch {n : Nat} (P : BinaryTree (Fin n)) (ops : Primitives n)
    (parent : List Bool) (child : Option (List Bool)) (before after : State n) : Prop :=
  Represents P before ∧ Represents P after ∧
  ∃ a upper lower rest,
    a ∈ before.auxiliaries ∧ parent ∈ a.path ∧
    DepthCut ops a upper lower parent.length ∧
    CacheCorrect P upper.cache upper.tree ∧ CacheCorrect P lower.cache lower.tree ∧
    let detached := if lower.path = [] then [] else [lower]
    match child with
    | none => before.auxiliaries.Perm (a :: rest) ∧
        after.auxiliaries.Perm (upper :: detached ++ rest)
    | some address => ∃ b result,
        b.path.head? = some address ∧
        before.auxiliaries.Perm (a :: b :: rest) ∧
        PathJoin ops upper b result ∧
        after.auxiliaries.Perm (result :: detached ++ rest)

structure Change (n : Nat) where
  parent : List Bool
  before : State n
  after : State n

/-- **Execution of a tango access.** `AccessExecution P ops history x s address u changes`
describes the rest of an access to `x` from position `address` of the linked tree of `s`, ending
in `u` and recording its `Switch` steps in `changes`. It is `found` when the linked tree holds `x`
at `address`, leaving the state unchanged with no changes; it is `descend` when the linked tree
holds another key at `address`, continuing at the child selected by comparison with `x`; it is
`switch` when `address` holds a key of the component containing `parent` at or below that
component's root, performing the `Switch` for the new preferred child and resuming at the root of
the component of `parent` in the new state. It permits repeated switches and switches where no
preferred child changed. A full access starts at the root `[]`, as used in
`TangoTree.access_correct`,
which separately requires distinct parents and exactly the parents whose preferred child changed. -/
inductive AccessExecution {n : Nat} (P : BinaryTree (Fin n)) (ops : Primitives n)
    (history : List (Fin n)) (x : Fin n) :
    State n → List Bool → State n → List (Change n) → Prop
  | found (s : State n) (address : List Bool)
      (h : s.linked.get (addressIndex address) = some x) :
      AccessExecution P ops history x s address s []
  | descend (s t : State n) (address : List Bool) (key : Fin n) (side : Bool)
      (changes : List (Change n))
      (hkey : s.linked.get (addressIndex address) = some key)
      (hside : (side = false ∧ x < key) ∨ (side = true ∧ key < x))
      (hrest : AccessExecution P ops history x s (address ++ [side]) t changes) :
      AccessExecution P ops history x s address t changes
  | switch (s t u : State n) (address resume parent : List Bool)
      (changes : List (Change n))
      (hactive : ∃ a ∈ s.auxiliaries, parent ∈ a.path ∧
        ∃ key, key ∈ a.tree ∧ s.linked.get (addressIndex address) = some key ∧
          (s.root a).IsPrefix address)
      (hstep : Switch P ops parent (preferredChild P (history ++ [x]) parent) s t)
      (hresume : ∃ a ∈ t.auxiliaries, parent ∈ a.path ∧ resume = t.root a)
      (hrest : AccessExecution P ops history x t resume u changes) :
      AccessExecution P ops history x s address u
        (⟨parent, s, t⟩ :: changes)

structure TangoTree {n : Nat} (P : BinaryTree (Fin n)) where
  primitives : Primitives n
  initial : State n
  initial_correct : RepresentsHistory P [] initial
  access : List (Fin n) → State n → Fin n → State n × List (Change n)
  access_correct : ∀ history s x, RepresentsHistory P history s →
    let result := access history s x
    RepresentsHistory P (history ++ [x]) result.1 ∧
    AccessExecution P primitives history x s [] result.1 result.2 ∧
    (result.2.map Change.parent).Nodup ∧
    (∀ parent, parent ∈ result.2.map Change.parent ↔
      preferredChild P history parent ≠ preferredChild P (history ++ [x]) parent)

/-- **Tango trees.** For a finite complete reference BST `P` on `[n]` (represented by `Fin n`),
construct a tango tree and its access operation. Every maximal preferred path is represented by
a valid red-black tree on exactly its keys; each node stores its reference depth and the attained
minimum and maximum reference depths in its auxiliary subtree. Auxiliary components are linked
into a single BST on all keys, with each child component attached at the empty slot where searches
for its keys leave its parent component. An access descends by comparisons and performs exactly
the preferred-child changes, cutting at the parent's depth and joining the newly preferred path
using balanced red-black split and concatenate operations; the resulting state represents the
extended access history. The complete-tree convention and preferred-child tie convention are
those of `PreferredPaths`; the source's perfect reference trees are included. The existing `join`
specifies concatenate's inorder contents; balance is required of the separate primitive outputs.

Source: Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004). -/
def_wanted tangoTree {n : Nat} (P : BinaryTree (Fin n)) (hP : IsReferenceTree P) : TangoTree P

end Cslib.Algorithms.Lean.BinarySearchTree.TangoTrees
