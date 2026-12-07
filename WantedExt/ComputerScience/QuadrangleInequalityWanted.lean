/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnuthYao.QuadrangleInequality

/-!
# The quadrangle inequality and monotonicity on intervals

The page's interval conditions, recurrence, root selection, and BST objective use the
definitions in `Cslib.Algorithms.Lean.KnuthYao`.
-/

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open scoped BigOperators

namespace Cslib.Algorithms.Lean.KnuthYao

/-- The quadrangle inequality and interval monotonicity have the stated interval formulations.
The interval recurrence has zero diagonal and minimizes over `i < k ≤ j`, selecting the largest
minimizing root. For Knuth's key-and-gap weight, its value at `(0, n)` is the attained minimum
weighted search cost of a BST on keys `1, …, n`. A node labelled `k : Fin n` holds key `k.val + 1`;
with root depth zero, keys are charged `depth + 1` and gaps are charged `depth`.

The cost type is a linearly ordered cancellative additive commutative monoid, so finite minima,
finite sums, and cancellation of the gap-weight offset are available.

Sources: F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings
of the 12th ACM Symposium on Theory of Computing (STOC), 1980, Section 2 and Example 2 of the
technical report version (Xerox PARC CSL-80-4); D. E. Knuth, "Optimum Binary Search Trees",
Acta Informatica 1 (1971). -/
public theorem_wanted quadrangleInequality_intervalRecurrence_spec {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (n : ℕ) (f w : ℕ → ℕ → R) (p q : ℕ → R) :
    (QuadrangleInequality n f ↔ ∀ (i i' j j' : ℕ),
      i ≤ i' → i' ≤ j → j ≤ j' → j' ≤ n →
        f i j + f i' j' ≤ f i j' + f i' j) ∧
    (MonotoneOnIntervals n f ↔ ∀ (i i' j j' : ℕ),
      i' ≤ j → j' ≤ n → Set.Icc i' j ⊆ Set.Icc i j' → f i' j ≤ f i j') ∧
    (∀ i : ℕ, i ≤ n → intervalCost w i i = 0) ∧
    (∀ (i j : ℕ) (h : i < j), j ≤ n →
      let K := largestOptimalRoot w i j h
      intervalCost w i j = w i j + (Finset.Ioc i j).inf' (Finset.nonempty_Ioc.mpr h)
        (fun k => intervalCost w i (k - 1) + intervalCost w k j) ∧
      K ∈ Finset.Ioc i j ∧
      (∀ k ∈ Finset.Ioc i j,
        intervalCost w i (K - 1) + intervalCost w K j ≤
          intervalCost w i (k - 1) + intervalCost w k j) ∧
      (∀ k ∈ Finset.Ioc i j,
        (∀ k' ∈ Finset.Ioc i j, intervalCost w i (k - 1) + intervalCost w k j ≤
          intervalCost w i (k' - 1) + intervalCost w k' j) → k ≤ K)) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ n →
      knuthWeight p q i j = ∑ k ∈ Finset.Ioc i j, p k + ∑ g ∈ Finset.Icc i j, q g) ∧
    IsLeast {z : R | ∃ (tree : BinaryTree (Fin n)) (_ : inorder tree = List.finRange n),
      weightedSearchCost p q tree = z} (intervalCost (knuthWeight p q) 0 n)

end Cslib.Algorithms.Lean.KnuthYao
