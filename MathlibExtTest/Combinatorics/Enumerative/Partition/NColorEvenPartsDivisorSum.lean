/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum
import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum

namespace MetaMathlibExt

open Finset

private lemma icc_one_three : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide

-- The smallest positive size has no even parts.
example : (∑ s ∈ nColorPartitions 1, (s.filter fun p => Even p.1).card) = 0 := by
  rw [nColor_selectedParts_eq_sum_divisors Even 1, show Icc 1 1 = ({1} : Finset ℕ) by decide,
    sum_singleton, show (1 : ℕ).divisors.filter Even = ∅ by decide, sum_empty]

-- At `k = 4`, count one removed part of size 4 or two of size 2 (of the same color).
example : (∑ s ∈ nColorPartitions 4, (s.filter fun p => Even p.1).card) = 12 := by
  rw [nColor_selectedParts_eq_sum_divisors Even 4,
    show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [sum_insert (show 1 ∉ ({2, 3, 4} : Finset ℕ) by decide),
    sum_insert (show 2 ∉ ({3, 4} : Finset ℕ) by decide),
    sum_insert (show 3 ∉ ({4} : Finset ℕ) by decide), sum_singleton,
    Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
    nColorPartitions_card_small.2.2.1, nColorPartitions_card_small.2.2.2.1]
  decide

-- The odd total size permits even parts, but has no contribution from `k = 5`.
example : (∑ s ∈ nColorPartitions 5, (s.filter fun p => Even p.1).card) = 18 := by
  rw [nColor_selectedParts_eq_sum_divisors Even 5,
    show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide,
    sum_insert (show 1 ∉ ({2, 3, 4, 5} : Finset ℕ) by decide),
    show (1 : ℕ).divisors.filter Even = ∅ by decide, sum_empty, zero_add]
  simp only [sum_insert (show 2 ∉ ({3, 4, 5} : Finset ℕ) by decide),
    sum_insert (show 3 ∉ ({4, 5} : Finset ℕ) by decide),
    sum_insert (show 4 ∉ ({5} : Finset ℕ) by decide), sum_singleton,
    Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
    nColorPartitions_card_small.2.2.1, nColorPartitions_card_small.2.2.2.1]
  decide

-- In size 3, the three colors of 3 contribute three, the two mixed odd/even partitions
-- contribute two, and 1+1+1 contributes three more.
private lemma oddParts_three :
    (∑ s ∈ nColorPartitions 3, (s.filter fun p => Odd p.1).card) = 8 := by
  let partitions : Finset (Multiset (ℕ × ℕ)) :=
    {{(3, 1)}, {(3, 2)}, {(3, 3)}, {(2, 1), (1, 1)}, {(2, 2), (1, 1)}, {(1, 1), (1, 1), (1, 1)}}
  have hsubset : partitions ⊆ nColorPartitions 3 := by
    intro s hs
    simp only [partitions, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_nColorPartitions] <;> decide
  have heq : partitions = nColorPartitions 3 := by
    refine eq_of_subset_of_card_le hsubset ?_
    rw [nColorPartitions_card_small.2.2.2.1]
    decide
  rw [← heq]
  decide

-- The odd-divisor weights at 1, 2 and 3 are 1, 1 and 4, so the convolution is 3 + 1 + 4.
example :
    ∑ s ∈ nColorPartitions 3, (s.filter fun p => Odd p.1).card =
      ∑ k ∈ Icc 1 3, sigmaOdd k * (nColorPartitions (3 - k)).card := by
  rw [oddParts_three, ← sum_by_odd_divisors]
  have hp : ((nColorPartsUpTo 3).toFinset.filter fun p => Odd p.1) =
      ({(1, 1), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := by
    ext ⟨d, c⟩
    simp only [mem_filter, List.mem_toFinset, mem_nColorPartsUpTo, Nat.odd_iff,
      mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [hp]
  simp only [sum_insert (show (1, 1) ∉ ({(3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) by decide),
    sum_insert (show (3, 1) ∉ ({(3, 2), (3, 3)} : Finset (ℕ × ℕ)) by decide),
    sum_insert (show (3, 2) ∉ ({(3, 3)} : Finset (ℕ × ℕ)) by decide), sum_singleton,
    Nat.reduceDiv, icc_one_three, show Icc 1 1 = ({1} : Finset ℕ) by decide,
    sum_insert (show 1 ∉ ({2, 3} : Finset ℕ) by decide),
    sum_insert (show 2 ∉ ({3} : Finset ℕ) by decide),
    Nat.reduceMul, Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
    nColorPartitions_card_small.2.2.1]
  decide

example (m : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ nColorPartitions m, (s.filter fun p => Even p.1).card =
      ∑ k ∈ Icc 1 m, sigmaEven k * (nColorPartitions (m - k)).card :=
  nColor_evenParts_eq_sum_sigmaEven m hm

example :
    ∑ s ∈ nColorPartitions 3, (s.filter fun p => Odd p.1).card =
      ∑ k ∈ Icc 1 3, sigmaOdd k * (nColorPartitions (3 - k)).card :=
  nColor_oddParts_eq_sum_sigmaOdd 3 (by decide)

end MetaMathlibExt
