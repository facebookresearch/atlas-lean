/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddDivisorValues
import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartitionParts

namespace MetaMathlibExt

open Finset

-- At size two, the only all-odd partition is two copies of the size-one part.
private theorem oddPartitionParts_two :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => ∀ p ∈ s, Odd p.1), s.card) = 2 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- The residual partitions are the empty partition and the singleton of size one.
-- Both odd-divisor sums are one, so the two summands each contribute one.
example : (∑ k ∈ Icc 1 2, sigmaOdd k *
    ((nColorPartitions (2 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card) = 2 := by
  have hzero : nColorPartitions 0 = {0} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((mem_nColorPartitions _ _).mpr (by decide +kernel))
    · rw [card_singleton, nColorPartitions_card_small.1]
  have hone : nColorPartitions 1 = {{(1, 1)}} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((mem_nColorPartitions _ _).mpr (by decide +kernel))
    · rw [card_singleton, nColorPartitions_card_small.2.1]
  have hs₁ : sigmaOdd 1 = 1 := sigmaOdd_two_pow 0
  have hs₂ : sigmaOdd 2 = 1 := sigmaOdd_two_pow 1
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide +kernel
  rw [hIcc, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  simp only [Nat.reduceSub, hzero, hone, hs₁, hs₂]
  decide +kernel

-- The client recovers the same total on the divisor-sum side.
example : (∑ k ∈ Icc 1 2, sigmaOdd k *
    ((nColorPartitions (2 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card) = 2 := by
  rw [← nColor_oddPartitionParts_eq_sum_sigmaOdd 2 (by decide), oddPartitionParts_two]

end MetaMathlibExt
