/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Quot

/-!
# Horton pruning and branch counts on unordered binary tree shapes

A planted full binary tree is represented by the subtree above its planting edge.
A drawing has no leaf labels; exchanging the children at any fork preserves its shape.
One pruning removes all leaves and suppresses the resulting unary vertices. In particular,
a cherry becomes a leaf, not the empty tree.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of
Horton laws*, arXiv:1905.02629v2, §§2.3–2.4, 7.8.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Horton

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- Nonempty, unlabelled, unordered full binary tree shapes. The planting edge is implicit. -/
def Shape := Quot (PlaneTree.Swap (α := Unit))

/-- Forget the left/right order at every fork in a drawing with unlabelled leaves. -/
def shape (t : PlaneTree Unit) : Shape := Quot.mk _ t

/-- The shape of one leaf. -/
def leaf : Shape := shape (.leaf ())

/-- Join two shapes at a new fork. -/
def fork : Shape → Shape → Shape :=
  Quot.map₂ PlaneTree.node (fun l _ _ h => PlaneTree.Swap.right l h)
    (fun _ _ r h => PlaneTree.Swap.left r h)

/-- Interchanging the two children at a fork makes no change to its shape. -/
theorem fork_comm (s t : Shape) : fork s t = fork t s := by
  induction s using Quot.ind with | _ l =>
    induction t using Quot.ind with | _ r => exact Quot.sound (.root l r)

/-- Number of leaves of a shape; every leaf starts a branch of order one. -/
def leafCount : Shape → ℕ :=
  Quot.lift (fun t => t.leaves.card) (fun _ _ h => congrArg Multiset.card (swap_leaves h))

@[simp] theorem leafCount_leaf : leafCount leaf = 1 := rfl

@[simp] theorem leafCount_fork (s t : Shape) :
    leafCount (fork s t) = leafCount s + leafCount t := by
  induction s using Quot.ind with | _ l =>
    induction t using Quot.ind with | _ r => exact Multiset.card_add _ _

/-- Suppress a unary vertex, keep a binary fork, and turn a childless vertex into a leaf. -/
def suppress : Option Shape → Option Shape → Shape
  | none, none => leaf
  | some s, none | none, some s => s
  | some s, some t => fork s t

private theorem suppress_comm (x y : Option Shape) : suppress x y = suppress y x := by
  cases x <;> cases y <;> first | rfl | exact fork_comm _ _

/-- Prune a drawing and forget the planar order of the result. -/
def pruneDrawing : PlaneTree Unit → Option Shape
  | .leaf _ => none
  | .node l r => some (suppress (pruneDrawing l) (pruneDrawing r))

/-- Pruning a drawing is invariant under a child exchange at any vertex. -/
theorem pruneDrawing_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    pruneDrawing s = pruneDrawing t := by
  induction h with
  | root l r => exact congrArg some (suppress_comm _ _)
  | left r h ih => simp only [pruneDrawing, ih]
  | right l h ih => simp only [pruneDrawing, ih]

/-- One Horton pruning: delete all leaves simultaneously and suppress the unary vertices.
The empty tree (`none`) is fixed. -/
def prune (t : Option Shape) : Option Shape :=
  t.bind (Quot.lift pruneDrawing (fun _ _ => pruneDrawing_swap))

@[simp] theorem prune_leaf : prune (some leaf) = none := rfl

/-- A fork survives one pruning, with unary vertices suppressed. -/
theorem prune_fork (s t : Shape) : prune (some (fork s t)) =
    some (suppress (prune (some s)) (prune (some t))) := by
  induction s using Quot.ind with | _ l => induction t using Quot.ind with | _ r => rfl

/-- Number of order-`j` branches. After `j - 1` prunings each maximal order-`j` branch
has become a single leaf. Order zero is not a branch order and has count zero. -/
def branchCount (t : Option Shape) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (prune^[j] t).elim 0 leafCount

@[simp] theorem branchCount_one (t : Shape) : branchCount (some t) 1 = leafCount t := rfl

/-- One pruning shifts every positive Horton branch order down by one. -/
theorem branchCount_prune (t : Option Shape) (j : ℕ) :
    branchCount (prune t) (j + 1) = branchCount t (j + 2) := by
  rw [branchCount, branchCount, Function.iterate_succ_apply]

end MathlibExt.Combinatorics.Horton
