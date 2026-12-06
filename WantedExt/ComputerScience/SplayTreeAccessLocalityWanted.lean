/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

/-- Rank separation from the fixed finger after accessing a key by splaying it. -/
def accessFingerDistance {α : Type*} [LinearOrder α]
    (tree : BinaryTree α) (f y : α) : ℕ :=
  let accessed := splay y tree
  Nat.dist (BinarySearchTree.rank f accessed) (BinarySearchTree.rank y accessed)

/-- Count distinct keys in the recent access prefix, stopping at the previous matching key
and including the current access. Indices are zero-based. -/
def accessWorkingSetNumber {α : Type*} [DecidableEq α]
    (xs : List α) (j : Fin xs.length) : ℕ :=
  let x := xs[j.val]
  let recent := (xs.take j.val).reverse.takeWhile (fun y => decide (y ≠ x))
  (x :: recent).toFinset.card

/-- **Finger distance and working-set numbers of an access sequence.** Let `s` be the finite
key set of a binary search tree, `xs` a finite sequence of accesses to keys of `s`, and `f ∈ s`
a fixed finger. For a stored key `y`, its rank separation from `f` after splaying is zero
when `y = f`, and otherwise the number of stored keys strictly between them plus one.
For the consecutive natural keys `{1, …, n}`, this is the absolute difference `Nat.dist f y`.

At a valid access index `j`, the working-set number is the number of distinct keys from
just after the latest earlier occurrence of `xs[j]` through `j`, including `xs[j]` itself.
If there is no earlier occurrence, the window starts at zero. The two alternatives for
`start` express precisely these cases. The search-tree ordering is the usual background
condition; the ambient key type need not be finite.

Source: D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the
ACM 32(3) (1985), 652–686, §2, p. 659, Theorem 3 and the definition preceding Theorem 4.
The working-set convention here includes the current access, so it is one greater than
the paper's count of distinct intervening keys. -/
theorem_wanted access_locality_spec :
    (∀ {α : Type*} [LinearOrder α] (tree : BinaryTree α) (s : Finset α)
      (xs : List α) (f : α)
      (hOrdered : BinarySearchTree.Ordered tree)
      (hKeys : (BinarySearchTree.inorder tree).toFinset = s)
      (hAccesses : ∀ x ∈ xs, x ∈ s) (hFinger : f ∈ s),
      (∀ (y : α) (hKey : y ∈ s), accessFingerDistance tree f y =
        if f = y then 0
        else (s.filter fun a => min f y < a ∧ a < max f y).card + 1) ∧
      (∀ (j : Fin xs.length) (start : ℕ) (hStart : start ≤ j.val)
        (hPrevious : (start = 0 ∧ ∀ i < j.val, xs[i]? ≠ some xs[j.val]) ∨
          (0 < start ∧ xs[start - 1]? = some xs[j.val] ∧
            ∀ i, start ≤ i → i < j.val → xs[i]? ≠ some xs[j.val])),
        accessWorkingSetNumber xs j =
          ((xs.drop start).take (j.val + 1 - start)).toFinset.card)) ∧
    (∀ (tree : BinaryTree ℕ) (n f y : ℕ)
      (hOrdered : BinarySearchTree.Ordered tree)
      (hKeys : (BinarySearchTree.inorder tree).toFinset = Finset.Icc 1 n)
      (hFinger : f ∈ Finset.Icc 1 n) (hKey : y ∈ Finset.Icc 1 n),
      accessFingerDistance tree f y = Nat.dist f y)

end Cslib.Algorithms.Lean.SplayTree
