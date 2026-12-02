/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolution

/-! # Checks of the partial sums of Fibonacci step sequences -/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

-- At the boundary n = p the last inner sum is empty.
example : (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (3 - 1 - k), fibStep 4 j) = 1 := by
  have h := fibStep_sub_one_eq_sum_sum 3 3 (by decide) (by decide)
  have h3 : fibStep 4 3 = 2 := by decide
  simpa [h3] using h.symm

-- The empty weight sum recovers the ordinary Fibonacci partial-sum formula.
example (n : ℕ) : (∑ k ∈ Finset.range (n + 1), fibStep 2 k) = fibStep 2 (n + 2) - 1 := by
  simpa using mul_sum_fibStep 2 n (by decide)

-- Reversing the two unequal weights at m = 4 would give 2, not 3.
example : fibStep 4 5 -
    (∑ k ∈ Finset.Icc 1 2, ((3 - k : ℕ) : ℤ) * fibStep 4 (1 + k)) - 1 = 3 := by
  have h := mul_sum_fibStep 4 1 (by decide)
  have hsum : (∑ k ∈ Finset.range (1 + 1), fibStep 4 k) = 1 := by decide
  simpa [hsum] using h.symm

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
