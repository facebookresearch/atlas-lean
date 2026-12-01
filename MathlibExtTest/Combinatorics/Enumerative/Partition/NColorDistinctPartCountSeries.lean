/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorDistinctPartCountSeries

open Finset MetaMathlibExt PowerSeries

-- The only distinct partitions of weight two are the two colors of the part of size two.
private theorem weight_two_part_counts :
    (∑ s ∈ (nColorPartitions 2).filter Multiset.Nodup, (s.filter fun p => p.1 = 2).card) = 2 ∧
    (∑ s ∈ (nColorPartitions 2).filter Multiset.Nodup, (s.filter fun p => p.1 = 1).card) = 0 ∧
    (∑ s ∈ (nColorPartitions 2).filter Multiset.Nodup, (s.filter fun p => p.1 = 0).card) = 0 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- The generating-function formula recovers these coefficients, including the zero-size case.
example :
    (∀ j ∈ ({0, 1, 2} : Finset ℕ),
      coeff 2 ((j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹ *
        PowerSeries.mk fun n => (((nColorPartitions n).filter Multiset.Nodup).card : ℚ)) =
        if j = 2 then 2 else 0) := by
  intro j hj
  rw [← nColor_distinctPartsCountOf_generatingFunction, coeff_mk]
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · simp [weight_two_part_counts.2.2]
  · simp [weight_two_part_counts.2.1]
  · simp [weight_two_part_counts.1]
