/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel

/-! # Wilber's interleave count for a fixed reference tree -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- Label a finite request list relative to a raw `BinaryTree` of keys. Keep requests found by
binary search (`contains`) in the subtree, preserving order and duplicates, and label each
retained request `true` exactly when binary search finds it in the right child. An empty tree
returns no labels. A raw unordered tree can contain a key that binary search misses. Strict
BST ordering justifies interpreting search as subtree membership: `true` means right, and
`false` means left, including hits on the root key.

Convention: Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations* (1989),
and Demaine et al., *Dynamic Optimality—Almost* (2007), as cited in ATLAS's interleave article. -/
def interleaveLabels {n : ℕ} (subtree : BinaryTree (Fin n))
    (requests : List (Fin n)) : List Bool :=
  match subtree with
  | .nil => []
  | .node key left right =>
      (requests.filter (contains · (.node key left right))).map (contains · right)

/-- At one subtree, keep the requests found by binary search in their original order and with
repetitions. Label them right if found by binary search in the right child and left otherwise.
For a strict BST these are the right-child keys versus the left-child keys and root hits.
Count the adjacent pairs with different labels; fewer than two labels give zero.

Convention: Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations* (1989),
and Demaine et al., *Dynamic Optimality—Almost* (2007), as cited in ATLAS's interleave article. -/
def interleaveAlternations {n : ℕ} (subtree : BinaryTree (Fin n))
    (requests : List (Fin n)) : ℕ :=
  let labels := interleaveLabels subtree requests
  (labels.zip labels.tail).countP (fun pair => pair.1 != pair.2)

/-- Sum the alternation counts once per node of a fixed reference tree. At each node, keep the
requests found by binary search in its subtree, in order and with duplicates, label them by
whether right-child search succeeds, and count adjacent label changes. On a strict BST these
are right versus left-or-root labels. The sum is zero for an empty tree or an empty request list.

Convention: Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations* (1989),
and Demaine et al., *Dynamic Optimality—Almost* (2007), as cited in ATLAS's interleave article. -/
def interleaveSum {n : ℕ} (requests : List (Fin n)) : BinaryTree (Fin n) → ℕ
  | .nil => 0
  | .node key left right =>
      interleaveAlternations (.node key left right) requests +
        interleaveSum requests left + interleaveSum requests right

/-- **Wilber's interleave (alternation) bound.** Fix a static strict BST `reference`
containing all `n > 0` keys. As in the access model, `Fin n` represents the keys `1, …, n`
by `i ↦ i.val + 1`. For every finite request sequence, restrict it at each node to that
node's subtree, preserving order and multiplicity. Label an access left if it is in the
left subtree or equals the node, and right if it is in the right subtree. The interleave
bound is the sum, over all nodes, of the numbers of consecutive unequal labels. This
definition does not assert a lower-bound inequality for the cost of serving the requests.

Sources: Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
SIAM Journal on Computing 18(1) (1989), FOCS (1986); Erik D. Demaine, Dion Harmon,
John Iacono and Mihai Pătraşcu, *Dynamic Optimality—Almost*, SIAM Journal on Computing
37(1) (2007), FOCS (2004). -/
def interleave_bound {n : ℕ} (reference : Tree n) :
    { bound : List (Fin n) → ℕ //
      ∀ requests, bound requests = interleaveSum requests reference.tree } :=
  ⟨fun requests => interleaveSum requests reference.tree, fun _ => rfl⟩

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
