/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumJacobsthalMulTrib

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumJacobsthalMulTrib

-- The first Jacobsthal numbers are `0, 1, 1, 3, 5, 11`.
example : jacobsthalSeq 5 = 11 := by decide

-- At `n = 3` the convolution is `J₁T₂ + J₂T₁ + J₃T₀ = 1 + 1 = 2`; the closed form is
-- `(2J₄ + J₅ - T₆ - T₄) / 2 = (10 + 11 - 13 - 4) / 2`.
example : ∑ j ∈ Finset.range (3 + 1), jacobsthalSeq j * fibStep 3 (3 - j) = 2 := by
  have h := two_mul_sum_jacobsthal_mul_trib 3
  have h' : 2 * jacobsthalSeq (3 + 1) + jacobsthalSeq (3 + 2) - fibStep 3 (3 + 3) -
      fibStep 3 (3 + 1) = 4 := by decide
  omega

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumJacobsthalMulTrib
