/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorDistinctPartCountSeries
import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum
import Mathlib.Tactic.NormNum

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

private theorem partitions_zero : nColorPartitions 0 = {0} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simp [nColorPartitions_card_small.1])
  intro s hs
  simp only [Finset.mem_singleton] at hs
  subst s
  simp [mem_nColorPartitions]

private theorem partitions_one : nColorPartitions 1 = {{(1, 1)}} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simp [nColorPartitions_card_small.2.1])
  intro s hs
  simp only [Finset.mem_singleton] at hs
  subst s
  simp [mem_nColorPartitions]

private theorem partitions_three : nColorPartitions 3 =
    {{(3, 1)}, {(3, 2)}, {(3, 3)}, {(2, 1), (1, 1)}, {(2, 2), (1, 1)},
      {(1, 1), (1, 1), (1, 1)}} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by
    rw [nColorPartitions_card_small.2.2.2.1]
    decide +kernel)
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_nColorPartitions] <;> decide +kernel

-- Two singleton partitions contribute two parts, and the convolution is 1 * 1 + 1 * 1.
example :
    ((∑ s ∈ (nColorPartitions 2).filter (fun s => s.Nodup ∧ Odd s.card), s.card) = 2) ∧
    ((∑ s ∈ (nColorPartitions 2).filter (fun s => s.Nodup ∧ Even s.card), s.card) = 0) ∧
    ((∑ k ∈ Icc 1 2,
      sigmaOdd k * ((nColorPartitions (2 - k)).filter Multiset.Nodup).card) = 2) := by
  have h1 : sigmaOdd 1 = 1 := by
    rw [← sum_odd_sizes_dvd_eq_sigmaOdd (m := 1) (by decide) (by decide)]
    decide +kernel
  have h2 : sigmaOdd 2 = 1 := by
    rw [← sum_odd_sizes_dvd_eq_sigmaOdd (m := 2) (by decide) (by decide)]
    decide +kernel
  rw [nColorPartitions_card_small.2.2.2.2]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [show Icc 1 2 = {1, 2} by decide]
  rw [sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [h1, h2, partitions_one, partitions_zero]
  decide +kernel

-- Weight three has both parity classes: three singletons and two distinct doubletons.
example :
    ((∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Odd s.card), s.card) = 3) ∧
    ((∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Even s.card), s.card) = 4) := by
  rw [partitions_three]
  decide +kernel

example :
    (∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions 3).filter (fun s => s.Nodup ∧ Even s.card), s.card =
      ∑ k ∈ Icc 1 3, sigmaOdd k * ((nColorPartitions (3 - k)).filter fun s => s.Nodup).card :=
  nColor_distinctTotalParts_eq_sum_sigmaOdd 3 (by decide)
