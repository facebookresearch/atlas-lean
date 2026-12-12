/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.BinPacking.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.BinPacking

open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingInstance)

/-- **Packings and the volume bound.** For natural item sizes that fit individually,
packings preserve multiplicities and obey the capacity constraint, the minimum bin count
is attained and is no greater than any feasible bin count, and every packing uses at least
the ceiling of the total size divided by the capacity. Two bins are jointly overfull exactly
when their concatenated contents do not fit in one bin.

The ceiling quotient is asserted for positive capacity, as in the source's unit-capacity
model. Packing validity and the minimum bin count also cover zero capacity and zero sizes.
The instance's third component is a decision-problem bin budget; the optimum is determined
by its items and capacity, independently of that budget.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press, 2011, §3.3, pp. 73–74. -/
theorem packings_volume_bound (i : BinPackingInstance)
    (hfit : ∀ a ∈ i.1, a ≤ i.2.1) :
    (∀ bins : List (List ℕ),
      IsPacking i.1 i.2.1 bins ↔
        bins.flatten.Perm i.1 ∧ ∀ b ∈ bins, b.sum ≤ i.2.1) ∧
    (∃ bins : List (List ℕ),
      bins.length = optBins i.1 i.2.1 hfit ∧ IsPacking i.1 i.2.1 bins) ∧
    (∀ bins : List (List ℕ), IsPacking i.1 i.2.1 bins →
      optBins i.1 i.2.1 hfit ≤ bins.length ∧
        (0 < i.2.1 → ⌈(i.1.sum : ℝ) / (i.2.1 : ℝ)⌉₊ ≤ bins.length)) ∧
    (∀ b b' : List ℕ,
      JointlyOverfull i.2.1 b b' ↔ ¬ (b ++ b').sum ≤ i.2.1) :=
  ⟨fun _ => isPacking_iff, exists_packing_optBins hfit,
    fun _ h => ⟨optBins_le hfit h, fun hC => ceil_volume_le h hC⟩,
    fun _ _ => jointlyOverfull_iff_not_fit⟩

end Cslib.Algorithms.Lean.Online.BinPacking
