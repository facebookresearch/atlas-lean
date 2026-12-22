/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CladeSizeMetaconcept

@[expose] public section

namespace WantedExt.Biology.CladeSizeMaximumWanted

open WantedExt.Biology.CladeSizeMetaconceptWanted

/-- **Maximum value of the clade size metaconcept.** Let `f` be increasing on `[2, ∞)` and let
`Φ_f` be the statistic of `cladeSizeMetaconcept n`. For every `n ≥ 1`, the maximum of `Φ_f` on
binary trees with `n` leaves is `f(2) + f(3) + ⋯ + f(n)`, written `∑_{i < n - 1} f(i + 2)` (an
empty sum, `0`, when `n = 1`); if `f` is also 2-positive (`0 < f x` for every `x ≥ 2`), this is
also its maximum on all rooted trees with `n` leaves and no vertex with exactly one child.

Source: Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, "Metaconcepts of rooted tree
balance", Bulletin of Mathematical Biology 87(9) (2025), 134, Proposition 3.23,
https://doi.org/10.1007/s11538-025-01509-y (arXiv:2506.08614). -/
public theorem_wanted cladeSizeMetaconcept_maximum (n : ℕ) (hn : 1 ≤ n)
    (f : RealGeTwo → ℝ) (hf : Monotone f) :
    IsGreatest {x : ℝ | ∃ T : RootedTree n, IsBinary T ∧
        x = (cladeSizeMetaconcept n hn).statistic f (treeShape T)}
      (∑ i ∈ Finset.range (n - 1), f ⟨(i : ℝ) + 2, le_add_of_nonneg_left (Nat.cast_nonneg i)⟩) ∧
    (TwoPositive f →
      IsGreatest {x : ℝ | ∃ T : RootedTree n,
          x = (cladeSizeMetaconcept n hn).statistic f (treeShape T)}
        (∑ i ∈ Finset.range (n - 1),
          f ⟨(i : ℝ) + 2, le_add_of_nonneg_left (Nat.cast_nonneg i)⟩))

end WantedExt.Biology.CladeSizeMaximumWanted
