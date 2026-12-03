/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic
-- Use the private list of gap depths that defines the expected search cost.
import all CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic

/-!
# The recursion of the expected search cost

Source: CLRS, fourth edition, Section 14.5, pages 400-407.
`expectedSearchCost_eq_of_recursion` characterizes the expected search cost of a tree whose inorder
traversal is `0, 1, …, n - 1` by the recursion of the cost over subtrees, stated with public tree
operations, so that other developments can use the cost without its private list of gap depths.
-/

set_option autoImplicit false
universe u

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open scoped BigOperators

namespace Cslib.Algorithms.Lean.OptimalBST

variable {R : Type u}

private def gapListCost [AddCommMonoid R] {n : Nat} (q : Vector R (n + 1)) :
    Nat → List Nat → R
  | _, [] => 0
  | first, depth :: rest => (depth + 1) • (q[first]?).getD 0 + gapListCost q (first + 1) rest

private theorem gapListCost_append [AddCommMonoid R] {n : Nat} (q : Vector R (n + 1))
    (first : Nat) (xs ys : List Nat) :
    gapListCost q first (xs ++ ys) =
      gapListCost q first xs + gapListCost q (first + xs.length) ys := by
  induction xs generalizing first with
  | nil => simp [gapListCost]
  | cons x xs ih =>
    simp only [List.cons_append, gapListCost, ih, List.length_cons, add_assoc]
    rw [Nat.add_comm 1 xs.length]

private theorem gapListCost_eq_sum [AddCommMonoid R] {n : Nat} (q : Vector R (n + 1))
    (depths : List Nat) (first : Nat) :
    gapListCost q first depths =
      ∑ i : Fin depths.length, (depths[i.val] + 1) • (q[first + i.val]?).getD 0 := by
  induction depths generalizing first with
  | nil => simp [gapListCost]
  | cons depth rest ih =>
    simp only [List.length_cons]
    rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
    simp only [gapListCost, Fin.val_zero, List.getElem_cons_zero, Nat.add_zero, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coeFn_mk, Fin.val_succ, List.getElem_cons_succ]
    rw [show first + 1 + i.val = first + (i.val + 1) by omega]

private theorem keyCost_add_gapListCost [AddCommMonoid R] {n : Nat} (p : Vector R n)
    (q : Vector R (n + 1)) (cost : Nat → Nat → BinaryTree (Fin n) → R)
    (nil : ∀ depth first (_ : first < n + 1), cost depth first .nil = (depth + 1) • q[first])
    (node : ∀ depth first (key : Fin n) left right,
      cost depth first (.node key left right) =
        (depth + 1) • p[key.val] + cost (depth + 1) first left +
          cost (depth + 1) (first + left.numLeaves) right) :
    ∀ (tree : BinaryTree (Fin n)) (depth first : Nat), first + tree.numLeaves ≤ n + 1 →
      keyCost p depth tree + gapListCost q first (dummyDepths tree depth) =
        cost depth first tree := by
  intro tree
  induction tree with
  | nil =>
    intro depth first h
    simp only [BinaryTree.numLeaves] at h
    simp [keyCost, dummyDepths, gapListCost, nil depth first (by omega),
      Vector.getElem?_eq_getElem (by omega : first < n + 1)]
  | node key left right ihLeft ihRight =>
    intro depth first h
    simp only [BinaryTree.numLeaves] at h
    rw [node, keyCost, dummyDepths, gapListCost_append, dummyDepths_length,
      ← ihLeft (depth + 1) first (by omega),
      ← ihRight (depth + 1) (first + left.numLeaves) (by omega)]
    ac_rfl

-- `expectedSearchCost` is the value at depth `0` and first gap `0` of every function
-- `cost depth first subtree` that satisfies the recursion of the expected search cost over the
-- subtrees of a tree: an empty subtree whose root has depth `depth` and which is the
-- `first`-th empty subtree from the left costs `(depth + 1) • q[first]`, and a node labelled
-- `key` with root depth `depth` costs `(depth + 1) • p[key]` plus the costs of its subtrees, the
-- right one starting after the empty subtrees of the left one.
public theorem expectedSearchCost_eq_of_recursion [AddCommMonoid R] {n : Nat}
    (p : Vector R n) (q : Vector R (n + 1)) (cost : Nat → Nat → BinaryTree (Fin n) → R)
    (nil : ∀ depth first (_ : first < n + 1), cost depth first .nil = (depth + 1) • q[first])
    (node : ∀ depth first (key : Fin n) left right,
      cost depth first (.node key left right) =
        (depth + 1) • p[key.val] + cost (depth + 1) first left +
          cost (depth + 1) (first + left.numLeaves) right)
    (tree : BinaryTree (Fin n)) (complete : inorder tree = List.finRange n) :
    expectedSearchCost n p q tree complete = cost 0 0 tree := by
  have hLeaves : tree.numLeaves = n + 1 := by
    rw [BinaryTree.numLeaves_eq_numNodes_succ, numNodes_eq_length_inorder, complete]
    simp
  have hLength : (dummyDepths tree 0).length = n + 1 := by
    rw [dummyDepths_length, hLeaves]
  rw [← keyCost_add_gapListCost p q cost nil node tree 0 0 (by omega), gapListCost_eq_sum,
    expectedSearchCost]
  change keyCost p 0 tree +
      (∑ i : Fin (n + 1), ((dummyDepths tree 0)[i.val]'(by omega) + 1) • q[i.val]) = _
  congr 1
  let e : Fin (n + 1) ≃ Fin (dummyDepths tree 0).length :=
    { toFun := fun i => ⟨i.val, by omega⟩
      invFun := fun i => ⟨i.val, by omega⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change ((dummyDepths tree 0)[i.val]'(by omega) + 1) • q[i.val] =
    ((dummyDepths tree 0)[i.val]'(by omega) + 1) • (q[0 + i.val]?).getD 0
  rw [Nat.zero_add, Vector.getElem?_eq_getElem i.isLt, Option.getD_some]

end Cslib.Algorithms.Lean.OptimalBST
