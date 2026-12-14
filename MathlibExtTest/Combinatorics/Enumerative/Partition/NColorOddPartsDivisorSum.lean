/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum

namespace MetaMathlibExt

open Finset

-- At size 2, only `1₁ + 1₁` survives the all-odd filter. The two colors of size 2 do not.
-- This also checks the residual partition count used at `m = 3`, `k = 1`.
example :
    ((nColorPartitions 2).filter (fun s => ∀ p ∈ s, Odd p.1)).card = 1 ∧
    (∑ s ∈ (nColorPartitions 2).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card), s.card) = 2 ∧
    (∑ s ∈ (nColorPartitions 2).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card) = 0 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

private lemma partitionsThree :
    nColorPartitions 3 =
      {{(1, 1), (1, 1), (1, 1)}, {(2, 1), (1, 1)}, {(2, 2), (1, 1)},
        {(3, 1)}, {(3, 2)}, {(3, 3)}} := by
  symm
  apply eq_of_subset_of_card_le
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (mem_nColorPartitions _ _).mpr (by decide +kernel)
  · rw [nColorPartitions_card_small.2.2.2.1]
    decide +kernel

-- At size 3, `1₁ + 1₁ + 1₁` contributes 3, and the three colors of size 3 contribute 1 each.
-- The mixed partitions `2ⱼ + 1₁` are excluded.
private lemma parityTotalsThree :
    (∑ s ∈ (nColorPartitions 3).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card), s.card) = 0 ∧
    (∑ s ∈ (nColorPartitions 3).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card) = 6 := by
  rw [partitionsThree]
  decide +kernel

-- The independently counted six parts give a client computation of the convolution.
example : (∑ k ∈ Icc 1 3, sigmaOdd k *
    ((nColorPartitions (3 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card) = 6 := by
  rw [← nColor_oddPartitionParts_byParity_eq_sum_sigmaOdd 3 (by decide),
    parityTotalsThree.1, parityTotalsThree.2, zero_add]

end MetaMathlibExt
