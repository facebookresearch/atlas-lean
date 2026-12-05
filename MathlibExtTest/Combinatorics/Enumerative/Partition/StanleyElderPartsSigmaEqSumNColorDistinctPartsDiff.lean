/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaEqSumNColorDistinctPartsDiff

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaEqSumNColorDistinctPartsDiff

open MetaMathlibExt

-- Odd distinct-parts total at `3`: three singleton partitions.
example : (∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Odd s.card), s.card) = 3 := by
  decide +kernel

-- Even distinct-parts total at `3`: two two-part partitions.
example : (∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Even s.card), s.card) = 4 := by
  decide +kernel

-- At `k = 3` the signed odd-minus-even difference is negative.
example : (((∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℤ) -
    ((∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ)) = -1 := by
  decide +kernel

-- The divisor-sum identity at `m = 1`.
example : (ArithmeticFunction.sigma 1 1 : ℤ) = 1 := by
  have h := sigma_eq_sum_nColor_distinctPartsDiff 1 (by decide)
  rw [h]
  decide +kernel

-- The divisor-sum identity at `m = 3`, with a negative summand.
example : (ArithmeticFunction.sigma 1 3 : ℤ) = 4 := by
  have h := sigma_eq_sum_nColor_distinctPartsDiff 3 (by decide)
  rw [h]
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaEqSumNColorDistinctPartsDiff
