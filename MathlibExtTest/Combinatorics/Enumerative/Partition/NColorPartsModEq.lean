/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum

/-! # Checks for the residue-class count in n-color partitions -/

namespace MetaMathlibExt

open Finset

-- The two colors of 2 each contribute one part; the partition 1+1 contributes none.
example : (∑ s ∈ nColorPartitions 2, (s.filter fun p => p.1 % 3 = 2).card) = 2 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- In the other nonzero residue class, the two copies of 1 both count.
example : (∑ s ∈ nColorPartitions 2, (s.filter fun p => p.1 % 3 = 1).card) = 2 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- At size 4, the selected divisor 2 contributes for j = 2 and j = 4 only,
-- giving 2 * C(2) + 2 * C(0) = 8.
private theorem residueTwoDivisorSum_four :
    (∑ j ∈ Icc 1 4, (∑ d ∈ j.divisors.filter (fun d => d % 3 = 2), d) *
      (nColorPartitions (4 - j)).card) = 8 := by
  rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
    nColorPartitions_card_small.2.2.1, nColorPartitions_card_small.2.2.2.1]
  decide +kernel

example : (∑ s ∈ nColorPartitions 4, (s.filter fun p => p.1 % 3 = 2).card) = 8 := by
  rw [nColor_partsModEq_eq_sum 4 3 2 (by decide) (by decide) (by decide)]
  exact residueTwoDivisorSum_four

-- The original specialization exposes the even-divisor weight as before.
example : (∑ j ∈ Icc 1 2, sigmaEven j * (nColorPartitions (2 - j)).card) = 2 := by
  rw [← nColor_evenParts_eq_sum_sigmaEven 2 (by decide), nColorPartitions_card_small.2.2.2.2]
  decide +kernel

end MetaMathlibExt
