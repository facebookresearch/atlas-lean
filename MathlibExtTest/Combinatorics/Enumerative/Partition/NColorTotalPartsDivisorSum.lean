/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum

/-! # Checks for the total number of parts of n-color partitions -/

namespace MetaMathlibExt

open Finset

-- The two colors of 2 contribute one part each; 1+1 contributes two parts.
-- The divisor weights for 1 and 2 are respectively 1 and 3, and C(1) = C(0) = 1.
example :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions 2).filter (fun s => Even s.card), s.card =
      ∑ k ∈ Icc 1 2, ArithmeticFunction.sigma 1 k * (nColorPartitions (2 - k)).card := by
  calc
    _ = 4 := by
      rw [nColorPartitions_card_small.2.2.2.2]
      decide +kernel
    _ = _ := by
      symm
      rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide +kernel,
        sum_insert (by decide), sum_singleton]
      simp only [Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
        ArithmeticFunction.sigma_apply, pow_one]
      decide +kernel

example :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions 2).filter (fun s => Even s.card), s.card =
      ∑ k ∈ Icc 1 2, ArithmeticFunction.sigma 1 k * (nColorPartitions (2 - k)).card :=
  nColor_totalParts_eq_sum_sigma 2 (by decide)

end MetaMathlibExt
