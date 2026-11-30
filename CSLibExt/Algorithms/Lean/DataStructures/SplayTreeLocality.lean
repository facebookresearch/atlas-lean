/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Locality Theorems for Splay Trees

For a splay tree on a finite key set and a sequence of accesses to stored keys, the fixed
finger distance counts the rank gap to a stored finger. The working-set number counts the
distinct keys after the previous occurrence of the current key (or from the start if there
is no previous occurrence), up to and including the current access. Thus the working-set
number here is one more than the paper's `t(j)`, which counts only before the current access.
Neither measurement depends on the tree shape; `BinarySearchTree.inorder` supplies the key
set, which is unchanged by a splay.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *Self-Adjusting Binary Search Trees*,
  Journal of the ACM 32(3) (1985), 652–686, §2, p. 659: Theorem 3 and the definition of
  `t(j)` preceding Theorem 4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

/-- **Finger distance.** Given a finite key set `s` in a linearly ordered type, the distance
from a finger `f` to a key `y` is zero if `f = y`, and otherwise one plus the number of keys
of `s` strictly between `f` and `y`, in either order. For keys `f, y ∈ s` this is their rank
separation. The formula is total, even when an endpoint is not in `s` (or `s` is empty).
For `s = {1, …, n}` and endpoints in `s`, this is `|y - f|`, the distance in Sleator and
Tarjan, *Self-Adjusting Binary Search Trees*, §2, p. 659, Theorem 3. -/
def fingerDist {α : Type*} [LinearOrder α] (s : Finset α) (f y : α) : ℕ :=
  if f = y then 0 else 1 + (s.filter fun a => min f y < a ∧ a < max f y).card

/-- **Working-set number.** For an access list `xs` with decidable equality on keys and a
valid zero-based index `j`, count each distinct key once in the window ending at `j`,
including `xs[j]`. The window starts just after the latest earlier occurrence of `xs[j]`,
or at the start of `xs` if there is no earlier occurrence. An immediate repeat has number
one, and an empty list has no valid index. The count is defined for any access list and
uses only equality of keys, not their order or the splay tree. It is one more than `t(j)` in
Sleator and Tarjan, *Self-Adjusting Binary Search Trees*, §2, p. 659, before Theorem 4. -/
def workingSetNumber {α : Type*} [DecidableEq α] (xs : List α) (j : Fin xs.length) : ℕ :=
  let x := xs[j.val]
  let recent := (xs.take j.val).reverse.takeWhile (fun y => decide (y ≠ x))
  (x :: recent).toFinset.card

/-- **Finger distance on consecutive natural keys.** For `f` and `y` in `{1, …, n}`, the
finger distance is `|y - f|` as a natural number, as used in Sleator and Tarjan,
*Self-Adjusting Binary Search Trees*, §2, p. 659, Theorem 3. -/
theorem fingerDist_Icc (n f y : ℕ) (hf : f ∈ Finset.Icc 1 n) (hy : y ∈ Finset.Icc 1 n) :
    fingerDist (Finset.Icc 1 n) f y = Nat.dist f y := by
  rcases eq_or_ne f y with rfl | hne
  · rw [fingerDist, ite_eq_left rfl, Nat.dist_eq_zero rfl]
  have hfilter : ((Finset.Icc 1 n).filter fun a => min f y < a ∧ a < max f y) =
      Finset.Ioo (min f y) (max f y) := by
    rw [Finset.mem_Icc] at hf hy
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
    exact ⟨And.right, fun h => ⟨⟨(le_min hf.1 hy.1).trans h.1.le,
      h.2.le.trans (max_le hf.2 hy.2)⟩, h⟩⟩
  rw [fingerDist, ite_eq_right hne, hfilter, Nat.card_Ioo, Nat.dist_eq_max_sub_min]
  omega

/-- **Splaying preserves finger distance.** For any binary tree `t` over a linearly ordered
key type and any keys `x`, `f` and `y`, splaying at `x` does not change the distance from `f`
to `y` measured on the finite set of keys from the inorder traversal. The equality also
holds when `t` is not ordered or one of the keys is absent. -/
theorem fingerDist_inorder_splay {α : Type*} [LinearOrder α] (t : BinaryTree α) (x f y : α) :
    fingerDist (BinarySearchTree.inorder (splay x t)).toFinset f y =
      fingerDist (BinarySearchTree.inorder t).toFinset f y := by
  rw [inorder_splay]

end Cslib.Algorithms.Lean.SplayTree
