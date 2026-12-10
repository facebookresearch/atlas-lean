/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import MathlibExt.NumberTheory.GeneralizedTauPartitionSum
import MathlibExt.NumberTheory.RamanujanTauModTwentyFive

open MetaMathlibExt

private def partitionsFive : Finset (Nat.Partition 5) :=
  {⟨{5}, by simp, by decide⟩,
   ⟨{4, 1}, by simp, by decide⟩,
   ⟨{3, 2}, by simp, by decide⟩,
   ⟨{3, 1, 1}, by simp, by decide⟩,
   ⟨{2, 2, 1}, by simp, by decide⟩,
   ⟨{2, 1, 1, 1}, by simp, by decide⟩,
   ⟨{1, 1, 1, 1, 1}, by simp, by decide⟩}

-- The partition-cardinality recurrence verifies that the list is exhaustive.
private theorem univ_eq_partitionsFive : Finset.univ = partitionsFive := by
  have h₂ := Nat.Partition.mul_card_eq_sum 2
  simp [show Finset.Icc 1 2 = {1, 2} by decide] at h₂
  have c₂ : Fintype.card (Nat.Partition 2) = 2 := by omega
  have h₃ := Nat.Partition.mul_card_eq_sum 3
  simp [show Finset.Icc 1 3 = {1, 2, 3} by decide, c₂] at h₃
  have c₃ : Fintype.card (Nat.Partition 3) = 3 := by omega
  have h₄ := Nat.Partition.mul_card_eq_sum 4
  norm_num [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, c₂, c₃] at h₄
  have c₄ : Fintype.card (Nat.Partition 4) = 5 := by omega
  have h₅ := Nat.Partition.mul_card_eq_sum 5
  norm_num [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, c₂, c₃, c₄] at h₅
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, show partitionsFive.card = 7 by decide]
  omega

-- The seven terms contribute -24 + 576 + 576 - 6624 - 6624 + 48576 - 42504.
private theorem tau_six : generalizedTau 24 6 = -6048 := by
  change generalizedTau ((24 : ℕ) : ℤ) (5 + 1) = -6048
  rw [(generalizedTau_succ_eq_partition_sum 24 (by decide) 5).1, univ_eq_partitionsFive]
  decide +kernel

-- Only `(s,t) = (0,0), (0,1), (1,0)` contribute: the sum is `6 - 1 - 3`.
private theorem sum_five :
    (∑ s ∈ Finset.range 6, ∑ t ∈ Finset.Icc (-5 : ℤ) 5,
      if 5 * (s * (s + 1) / 2) + 5 * pentagonal t ≤ 5 then
        (((s : ℤ) + t).negOnePow : ℤ) * ((2 * s + 1 : ℕ) : ℤ) *
          ((Nat.Partition.restricted (5 - 5 * (s * (s + 1) / 2) - 5 * pentagonal t)
              (¬ 5 ∣ ·)).card : ℤ)
      else 0) = 2 := by
  have h₅ : (Nat.Partition.restricted 5 (¬ 5 ∣ ·)).card = 6 := by
    rw [Nat.Partition.restricted, univ_eq_partitionsFive]
    decide +kernel
  have h₀ : (Nat.Partition.restricted 0 (¬ 5 ∣ ·)).card = 1 := by decide
  have hcount (a b : ℕ) (h : 5 * a + 5 * b ≤ 5) :
      ((Nat.Partition.restricted (5 - 5 * a - 5 * b) (¬ 5 ∣ ·)).card : ℤ) =
        if a = 0 ∧ b = 0 then 6 else 1 := by
    split_ifs with hab
    · have hidx : 5 - 5 * a - 5 * b = 5 := by omega
      rw [hidx, h₅]
      rfl
    · have hidx : 5 - 5 * a - 5 * b = 0 := by omega
      rw [hidx, h₀]
      rfl
  calc
    _ = ∑ s ∈ Finset.range 6, ∑ t ∈ Finset.Icc (-5 : ℤ) 5,
          if 5 * (s * (s + 1) / 2) + 5 * pentagonal t ≤ 5 then
            (((s : ℤ) + t).negOnePow : ℤ) * ((2 * s + 1 : ℕ) : ℤ) *
              (if s * (s + 1) / 2 = 0 ∧ pentagonal t = 0 then 6 else 1)
          else 0 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 5 * (s * (s + 1) / 2) + 5 * pentagonal t ≤ 5
      · simp only [ite_eq_left h, hcount _ _ h]
      · simp only [ite_eq_right h]
    _ = 2 := by
      simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
      decide +kernel

-- Check the congruence without using the new theorem.
example : generalizedTau 24 6 ≡ 2 [ZMOD 25] := by
  rw [tau_six]
  decide

-- Client use of the new theorem: the independently computed sum gives the residue.
example : generalizedTau 24 6 ≡ 2 [ZMOD 25] := by
  rw [← sum_five]
  exact ramanujanTau_succ_modEq_five_regular_sum_twentyfive 5 (by decide)
