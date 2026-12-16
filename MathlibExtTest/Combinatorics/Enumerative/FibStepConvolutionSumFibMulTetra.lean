/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibMulTetra

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibMulTetra

-- At `n = 5` the convolution is `F₁Q₄ + F₂Q₃ + F₃Q₂ + F₄Q₁ + F₅Q₀ = 4 + 2 + 2 + 3 = 11`,
-- and the closed form is `Q₆ + Q₄ - F₆ = 15 + 4 - 8`.
example : ∑ j ∈ Finset.range (5 + 1), fibStep 2 j * fibStep 4 (5 - j) = 11 := by
  rw [sum_fib_mul_tetra 5]
  decide

-- At `n = 0` the term `Q_{n-1}` is `Q₀ = 0`, so the closed form is `Q₁ - F₁ = 0`.
example : fibStep 4 (0 + 1) + fibStep 4 (0 - 1) - fibStep 2 (0 + 1) = 0 := by decide

example (n : ℕ) : ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 4 (n - j) =
    fibStep 4 (n + 1) + fibStep 4 (n - 1) - fibStep 2 (n + 1) :=
  sum_fib_mul_tetra n

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibMulTetra
