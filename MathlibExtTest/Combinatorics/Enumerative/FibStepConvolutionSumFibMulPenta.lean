/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibMulPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibMulPenta

-- At `n = 3` the convolution is `F₁P₂ + F₂P₁ + F₃P₀ = 2`, and `P₅ + P₂ - F₅ = 8 + 1 - 5 = 4`.
example : ∑ j ∈ Finset.range (3 + 1), fibStep 2 j * fibStep 5 (3 - j) = 2 := by
  have h := two_mul_sum_fib_mul_penta 3
  have h' : fibStep 5 (3 + 2) + fibStep 5 (3 - 1) - fibStep 2 (3 + 2) = 4 := by decide
  omega

-- At `n = 0` the term `P_{n-1}` is `P₀ = 0`.
example : fibStep 5 (0 + 2) + fibStep 5 (0 - 1) - fibStep 2 (0 + 2) = 0 := by decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibMulPenta
