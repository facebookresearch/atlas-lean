/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

namespace WantedExt.Biology.BalanceValueFullyBalancedWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

/-- The fully balanced binary tree of height `h` as a drawing: the one-vertex tree for `h = 0`,
and for `h ≥ 1` the tree whose root has two copies of the fully balanced tree of height `h - 1`
as children, so that its `2^h` leaves all have depth `h`. -/
def fullyBalancedTree : ℕ → PlaneTree Unit
  | 0 => .leaf ()
  | h + 1 => .node (fullyBalancedTree h) (fullyBalancedTree h)

/-- **The fully balanced tree minimizes the balance value metaconcept.** Let `f : ℝ≥0 → ℝ` be
increasing. The balance value metaconcept of a rooted binary tree `t` (a `PlaneTree Unit`) is
the sum of `f` over the balance values of its inner vertices,
`(t.balanceValues.map fun b => f b).sum`. For every `h ≥ 0`, the fully balanced tree of height
`h` has `2^h` leaves and minimizes this value over binary trees with `2^h` leaves. If `f` is
strictly increasing, it is the unique minimizer: every binary tree with `2^h` leaves and the
same value differs from it only by exchanges of children.

Source: Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, "Metaconcepts of rooted tree
balance", Bulletin of Mathematical Biology 87(9) (2025), 134, Theorem 3.6, part 2,
https://doi.org/10.1007/s11538-025-01509-y (arXiv:2506.08614). -/
public theorem_wanted fullyBalancedTree_minimizes_balanceValueMetaconcept (h : ℕ)
    (f : ℝ≥0 → ℝ) (hf : Monotone f) :
    (fullyBalancedTree h).leaves.card = 2 ^ h ∧
    (∀ t : PlaneTree Unit, t.leaves.card = 2 ^ h →
      ((fullyBalancedTree h).balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum ≤
        (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum) ∧
    (StrictMono f → ∀ t : PlaneTree Unit, t.leaves.card = 2 ^ h →
      (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum =
        ((fullyBalancedTree h).balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum →
      Relation.EqvGen PlaneTree.Swap t (fullyBalancedTree h))

end WantedExt.Biology.BalanceValueFullyBalancedWanted
