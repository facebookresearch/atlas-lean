/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance

/-!
# Finite total variation and products

Finite total variation is half the sum of absolute differences. Taking the joint law with
an identical independent factor of mass one preserves this distance. This is the one-factor
step used in bounding the distance between product laws.
-/

@[expose] public section

namespace MathlibExt.Probability.FiniteStatisticalDistance

open MathlibExt.Probability.MarkovMixing (tvDist)

/-- Adding an independent factor with finite nonnegative masses `π` of total mass one leaves
finite total variation unchanged. The two masses `p` and `q` are on the same finite type. -/
theorem tvDist_sharedMass_const {σ α : Type*} [Fintype σ] [Fintype α]
    {π : σ → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπsum : ∑ s, π s = 1) (p q : α → ℝ) :
    tvDist (sharedMass π fun _ => p) (sharedMass π fun _ => q) = tvDist p q := by
  rw [tvDist_sharedMass hπ, ← Finset.sum_mul, hπsum, one_mul]

end MathlibExt.Probability.FiniteStatisticalDistance
