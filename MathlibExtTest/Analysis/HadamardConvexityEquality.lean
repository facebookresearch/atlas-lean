/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HadamardConvexityEquality

/-!
# Tests for equality in Hadamard convexity

The conjecture implies punctured two-sided convergence and genuine first and
second differentiability on a punctured logarithmic neighborhood.

Sources: Hayman and Lingham, Research Problems in Function Theory,
arXiv:1809.07200, Problem 2.18 and Update 2.18,
https://arxiv.org/html/1809.07200; R. R. London,
A note on Hadamard's three circles theorem, Bull. London Math. Soc. 9 (1977),
no. 2, 182-185, https://doi.org/10.1112/blms/9.2.182.
-/

namespace MathlibExtTest.Analysis.HadamardConvexityEquality

open MathlibExt.Analysis.HadamardConvexityEqualityWanted

example : ∃ f : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ Differentiable ℂ f ∧
    Complex.IsTranscendental f ∧
    Filter.Tendsto (hadamardB f) (nhdsWithin r {r}ᶜ) (nhds 0) := by
  obtain ⟨f, r, hr, hf, ht, _, _, hright, hleft⟩ := conjecture_holds
  refine ⟨f, r, hr, hf, ht, ?_⟩
  have h := hright.sup hleft
  rwa [← nhdsWithin_union, Set.Ioi_union_Iio] at h

example : ∃ f : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ Differentiable ℂ f ∧
    Complex.IsTranscendental f ∧
    ∀ᶠ s in nhdsWithin (Real.log r) {Real.log r}ᶜ,
      DifferentiableAt ℝ (logMaxModulus f) s ∧
        DifferentiableAt ℝ (deriv (logMaxModulus f)) s := by
  obtain ⟨f, r, hr, hf, ht, hright, hleft, _, _⟩ := conjecture_holds
  refine ⟨f, r, hr, hf, ht, ?_⟩
  have h := Filter.eventually_sup.mpr ⟨hright, hleft⟩
  rwa [← nhdsWithin_union, Set.Ioi_union_Iio] at h

end MathlibExtTest.Analysis.HadamardConvexityEquality
