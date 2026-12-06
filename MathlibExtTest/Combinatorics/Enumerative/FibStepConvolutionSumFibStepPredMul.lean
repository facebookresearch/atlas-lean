/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepPredMul

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibStepPredMul

-- At `m = 2` and `n = 2` both sides are `1`: the one-step numbers are `0, 1, 1, ...`.
example : ∑ j ∈ Finset.range (2 + 1), fibStep (2 - 1) j * fibStep 2 (2 - j) = 1 := by decide

example : ∑ j ∈ Finset.range (2 - 1), 2 ^ j *
    (fibStep (2 - 1) (2 - 1 - j) - fibStep 2 (2 - 2 - j)) = 1 := by decide

-- The identity at the tribonacci and tetranacci numbers (`m = 4`) for `n = 4`.
example : ∑ j ∈ Finset.range (4 + 1), fibStep (4 - 1) j * fibStep 4 (4 - j) =
    ∑ j ∈ Finset.range (4 - 1), 2 ^ j *
      (fibStep (4 - 1) (4 - 1 - j) - fibStep 4 (4 - 2 - j)) :=
  sum_fibStep_pred_mul 4 4 (by norm_num) (by norm_num)

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumFibStepPredMul
