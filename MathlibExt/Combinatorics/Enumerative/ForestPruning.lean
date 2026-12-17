/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic

/-!
# Parallel chain pruning and Waterman order of ordered forests

An ordered forest of rooted plane trees is encoded via its left-child, right-sibling
representation as an unlabelled binary tree `BinaryTree Unit`, where `node () a b` stands for
the bracketed forest `(a)b` with child forest `a` and right-sibling forest `b`.

One round of parallel chain pruning deletes every maximal nonbranching subtree (equivalently,
every maximal balanced substring `((…))` in the corresponding Dyck word) simultaneously.
The pruning order (Waterman's order) is the number of rounds needed to reach the empty forest.

## References

- [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
  (§§1, 3)][jin2012expected]
-/

@[expose] public section

namespace BinaryTree

/-- Whether an unlabelled binary tree, read in left-child right-sibling encoding as an ordered
forest, is a single unary chain (including the empty forest).

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def isChain : BinaryTree Unit → Bool
  | .nil => true
  | .node _ a .nil => a.isChain
  | .node _ _ (.node ..) => false

/-- One round of parallel chain pruning on an ordered forest encoded as an unlabelled binary
tree: a root node $(a)b$ is deleted with its entire child subtree $a$ precisely when $a$ is a
unary chain, and otherwise both $a$ and $b$ are pruned recursively without re-testing the
surviving root in the same round.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def prune : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node _ a b => if a.isChain then b.prune else .node () a.prune b.prune

private theorem prune_bounds (f : BinaryTree Unit) :
    f.prune.numNodes ≤ f.numNodes ∧ (f ≠ .nil → f.prune.numNodes < f.numNodes) := by
  induction f with
  | nil => simp [prune]
  | node _ a b ha hb =>
    by_cases h : a.isChain = true
    · simp [prune, h]; omega
    · have hn : a ≠ .nil := by rintro rfl; exact h rfl
      have := ha.2 hn
      simp [prune, h]; omega

/-- For every nonempty unlabelled binary tree $f$, one round of parallel chain pruning strictly
decreases the number of internal nodes. -/
theorem numNodes_prune_lt (f : BinaryTree Unit) (hf : f ≠ .nil) :
    f.prune.numNodes < f.numNodes :=
  (prune_bounds f).2 hf

/-- The parallel chain-pruning order (Waterman's order) of an ordered forest encoded as an
unlabelled binary tree, defined as the number of parallel pruning rounds needed to reduce it to
the empty tree.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def pruningOrder (f : BinaryTree Unit) : ℕ :=
  match f with
  | .nil => 0
  | .node u a b => pruningOrder (prune (.node u a b)) + 1
termination_by f.numNodes
decreasing_by exact numNodes_prune_lt _ (by simp)

/-- The parallel chain-pruning order of the empty binary tree is $0$. -/
@[simp] theorem pruningOrder_nil : pruningOrder .nil = 0 := by
  rw [pruningOrder]

/-- For every nonempty unlabelled binary tree $f$, its parallel chain-pruning order equals one
plus the pruning order of the tree obtained by a single pruning round. -/
theorem pruningOrder_eq_succ_of_ne_nil {f : BinaryTree Unit} (h : f ≠ .nil) :
    f.pruningOrder = f.prune.pruningOrder + 1 := by
  cases f with
  | nil => exact absurd rfl h
  | node u a b => rw [pruningOrder]

/-- For every unlabelled binary tree $f$, its parallel chain-pruning order is at most its
number of internal nodes. -/
theorem pruningOrder_le_numNodes (f : BinaryTree Unit) : f.pruningOrder ≤ f.numNodes := by
  by_cases h : f = .nil
  · subst f; simp
  · rw [pruningOrder_eq_succ_of_ne_nil h]
    have := pruningOrder_le_numNodes f.prune
    have := numNodes_prune_lt f h
    omega
termination_by f.numNodes
decreasing_by exact numNodes_prune_lt _ h

end BinaryTree
