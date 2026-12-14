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

namespace WantedExt.Biology.BalanceValueMaximumWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

/-- **Maximum value of the balance value metaconcept.** Let `f : ℝ≥0 → ℝ` be increasing. The
balance value metaconcept of a rooted binary tree `t` (a `PlaneTree Unit`, whose drawings that
differ by exchanges of children have the same value) is the sum of `f` over the balance values
of its inner vertices, `(t.balanceValues.map fun b => f b).sum`. For every `n ≥ 1`, its maximum
over binary trees with `n` leaves is `f(0) + f(1) + ⋯ + f(n - 2)`, written
`∑_{i < n - 1} f(i)` (an empty sum, `0`, when `n = 1`).

Source: Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, "Metaconcepts of rooted tree
balance", Bulletin of Mathematical Biology 87(9) (2025), 134, Proposition 3.12, first
statement, https://doi.org/10.1007/s11538-025-01509-y (arXiv:2506.08614). -/
public theorem_wanted balanceValueMetaconcept_maximum (n : ℕ) (hn : 1 ≤ n) (f : ℝ≥0 → ℝ)
    (hf : Monotone f) :
    IsGreatest {x : ℝ | ∃ t : PlaneTree Unit, t.leaves.card = n ∧
        x = (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum}
      (∑ i ∈ Finset.range (n - 1), f (i : ℝ≥0))

end WantedExt.Biology.BalanceValueMaximumWanted
