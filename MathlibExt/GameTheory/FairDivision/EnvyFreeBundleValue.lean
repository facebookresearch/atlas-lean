/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Envy-freeness by bundle values

For finitely many goods, compare bundles by summing over all goods and counting each good
only in the sum for its owner. This form of the envy-free condition is convenient for computing
with an allocation given as a function from goods to agents.
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Envy-freeness as a comparison of sums.** For a finite type of goods and an agent type
with decidable equality, a complete allocation `A` with additive real valuations `v` is
envy-free if and only if for every pair of agents `i, j`, the sum of `v i g` over goods assigned
to `j` is at most the sum over goods assigned to `i`. Both sums range over all goods, with a
zero term whenever the good is not assigned to the corresponding agent. -/
theorem isEF_iff_sum_ite_le {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) :
    IsEF v A ↔ ∀ i j, (∑ g, if A g = j then v i g else 0) ≤
      ∑ g, if A g = i then v i g else 0 := by
  simp only [IsEF, value, bundleValue, bundle, Finset.sum_filter]

end MathlibExt.GameTheory.FairDivision.Indivisible

end
