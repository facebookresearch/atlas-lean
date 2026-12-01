/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartitionParts

namespace MetaMathlibExt

open Finset

-- At size two, the only all-odd partition is two copies of the size-one part.
private theorem oddPartitionParts_two :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => ∀ p ∈ s, Odd p.1), s.card) = 2 := by
  rw [nColorPartitions_card_small.2.2.2.2]
  decide +kernel

-- The client recovers the same total on the divisor-sum side.
example : (∑ k ∈ Icc 1 2, sigmaOdd k *
    ((nColorPartitions (2 - k)).filter fun s => ∀ p ∈ s, Odd p.1).card) = 2 := by
  rw [← nColor_oddPartitionParts_eq_sum_sigmaOdd 2 (by decide), oddPartitionParts_two]

end MetaMathlibExt
