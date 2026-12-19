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

namespace WantedExt.Biology.BalanceValueCaterpillarWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

/-- The caterpillar with `n ≥ 1` leaves as a binary tree drawing: the one-vertex tree for
`n = 1` (and, by convention, for `n = 0`), and for `n ≥ 2` the tree whose root has a leaf and
the caterpillar with `n - 1` leaves as children, so that it has exactly one cherry. -/
def caterpillarTree : ℕ → PlaneTree Unit
  | 0 => .leaf ()
  | 1 => .leaf ()
  | n + 2 => .node (caterpillarTree (n + 1)) (.leaf ())

/-- **The caterpillar maximizes the balance value metaconcept.** Let `f : ℝ≥0 → ℝ` be increasing.
The balance value metaconcept of a rooted binary tree `t` (a `PlaneTree Unit`) is the sum of
`f` over the balance values of its inner vertices, `(t.balanceValues.map fun b => f b).sum`.
For every `n ≥ 1`, the caterpillar with `n` leaves has `n` leaves and maximizes this value over
binary trees with `n` leaves. If `f` is strictly increasing, it is the unique maximizer: every
binary tree with `n` leaves and the same value differs from it only by exchanges of children.

Source: Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, "Metaconcepts of rooted tree
balance", Bulletin of Mathematical Biology 87(9) (2025), 134, Lemma 3.4 and Theorem 3.6,
part 1, https://doi.org/10.1007/s11538-025-01509-y (arXiv:2506.08614). -/
public theorem_wanted caterpillarTree_maximizes_balanceValueMetaconcept (n : ℕ) (hn : 1 ≤ n)
    (f : ℝ≥0 → ℝ) (hf : Monotone f) :
    (caterpillarTree n).leaves.card = n ∧
    (∀ t : PlaneTree Unit, t.leaves.card = n →
      (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum ≤
        ((caterpillarTree n).balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum) ∧
    (StrictMono f → ∀ t : PlaneTree Unit, t.leaves.card = n →
      (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum =
        ((caterpillarTree n).balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum →
      Relation.EqvGen PlaneTree.Swap t (caterpillarTree n))

end WantedExt.Biology.BalanceValueCaterpillarWanted
