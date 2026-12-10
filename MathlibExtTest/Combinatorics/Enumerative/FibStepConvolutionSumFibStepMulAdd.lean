/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

-- The right-hand side at `m = 1`, `n = 5` is `F⁽³⁾₅ - F⁽¹⁾₅ = 7 - 1 = 6`.
example : fibStep 3 5 - fibStep 1 5 = 6 := by decide

-- At `n = m` the sum is empty, so the two step numbers agree: `F⁽⁴⁾₂ = F⁽²⁾₂`.
example : fibStep (2 + 2) 2 = fibStep 2 2 := by
  have h := sum_fibStep_mul_add 2 2 (by norm_num) le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty] at h
  omega

-- The identity at `m = 1`, `n = 5`, with the right-hand side evaluated.
example : ∑ j ∈ Finset.range (5 - 1), fibStep 1 j *
    (fibStep (1 + 2) (5 - 1 - j) + fibStep (1 + 2) (5 - 1 - j - 1)) = 6 := by
  rw [sum_fibStep_mul_add 1 5 (by norm_num) (by norm_num)]
  decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd
