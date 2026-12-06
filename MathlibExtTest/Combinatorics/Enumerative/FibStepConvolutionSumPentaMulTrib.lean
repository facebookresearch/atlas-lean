/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumPentaMulTrib

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumPentaMulTrib

-- At `n = 3` the convolution is `P₁T₂ + P₂T₁ + P₃T₀ = 2`, and
-- `P₆ + P₄ + P₂ - T₆ - T₄ = 16 + 4 + 1 - 13 - 4 = 4`.
example : ∑ j ∈ Finset.range (3 + 1), fibStep 5 j * fibStep 3 (3 - j) = 2 := by
  have h := two_mul_sum_penta_mul_trib 3
  have h' : fibStep 5 (3 + 3) + fibStep 5 (3 + 1) + fibStep 5 (3 - 1) -
      fibStep 3 (3 + 3) - fibStep 3 (3 + 1) = 4 := by decide
  omega

-- At `n = 0` the term `P_{n-1}` is `P₀ = 0`: `P₃ + P₁ - T₃ - T₁ = 2 + 1 - 2 - 1 = 0`.
example : fibStep 5 (0 + 3) + fibStep 5 (0 + 1) + fibStep 5 (0 - 1) -
    fibStep 3 (0 + 3) - fibStep 3 (0 + 1) = 0 := by decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumPentaMulTrib
