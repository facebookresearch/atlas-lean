/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedTauPartitionSum

namespace MathlibExtTest.NumberTheory.GeneralizedTauPartitionSum

open MetaMathlibExt PowerSeries

private def signedSum (k n : ℕ) : ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => ∀ a ∈ p.parts, p.parts.count a ≤ k),
    ∏ a ∈ p.parts.toFinset, (-1 : ℤ) ^ p.parts.count a * (k.choose (p.parts.count a) : ℤ)

private def unsignedSum (k n : ℕ) : ℤ :=
  ∑ p : Nat.Partition n,
    ∏ a ∈ p.parts.toFinset, ((p.parts.count a + k - 1).choose (k - 1) : ℤ)

-- The empty partition contributes the empty product on both sides.
example : generalizedTau 1 1 = signedSum 1 0 ∧ generalizedTau (-1) 1 = unsignedSum 1 0 := by
  rw [generalizedTau_one, generalizedTau_one]
  decide

-- For k = 2 and n = 1, the only partition is [1]. Compute each sum and each series coefficient.
example : generalizedTau 2 2 = signedSum 2 1 ∧ generalizedTau (-2) 2 = unsignedSum 2 1 := by
  have c₁ : coeff 1 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
  have pairs : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have d₁ : coeff 1 (pentagonalSeries ℤ ^ 2) = -2 := by
    rw [pow_two, coeff_mul, pairs]
    norm_num [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int, c₁]
  have h₀ : coeff 0 (pentagonalSeries ℤ ^ 2) = 1 := by
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]
  have h := congrArg (coeff 1) (generalizedTau_neg_natCast_mul_pentagonalSeries_pow 2)
  rw [coeff_mul, pairs] at h
  simp [coeff_mk, generalizedTau_one, h₀, d₁] at h
  have hneg : generalizedTau (-2) 2 = 2 := by omega
  have hpos : generalizedTau 2 2 = -2 := by
    change generalizedTau ((2 : ℕ) : ℤ) (1 + 1) = -2
    rw [generalizedTau_natCast, coeff_succ_X_mul, d₁]
  rw [hpos, hneg]
  norm_num [signedSum, unsignedSum, Nat.choose]

-- The repeated part is excluded at k = 1 and admitted at k = 2. In the reciprocal sum
-- its binomial weight is 3 at k = 2, not the weight 2 for a part occurring once.
example :
    let p := Nat.Partition.ofSums 2 ({1, 1} : Multiset ℕ) (by decide)
    p ∉ Finset.univ.filter (fun q : Nat.Partition 2 => ∀ a ∈ q.parts, q.parts.count a ≤ 1) ∧
    p ∈ Finset.univ.filter (fun q : Nat.Partition 2 => ∀ a ∈ q.parts, q.parts.count a ≤ 2) ∧
    (∏ a ∈ p.parts.toFinset, (-1 : ℤ) ^ p.parts.count a * ((2 : ℕ).choose (p.parts.count a) : ℤ))
      = 1 ∧
    (∏ a ∈ p.parts.toFinset, ((p.parts.count a + 2 - 1).choose (2 - 1) : ℤ)) = 3 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  decide

-- A client uses the theorem at the same cutoff without unfolding its proof.
example : generalizedTau 1 3 = signedSum 1 2 ∧ generalizedTau (-1) 3 = unsignedSum 1 2 :=
  generalizedTau_succ_eq_partition_sum 1 (by decide) 2

-- The unique partition [1] contributes -2 at k = 2, but its frequency has even weight.
example : generalizedTau 2 2 ≡
    ((Finset.univ.filter fun p : Nat.Partition 1 => ∀ i ∈ p.parts,
      p.parts.count i ∈ (Finset.Icc 1 2).filter (fun a => Odd ((2 : ℕ).choose a))).card : ℤ)
    [ZMOD 2] := by
  have hτ : generalizedTau 2 2 = -2 := by
    change generalizedTau ((2 : ℕ) : ℤ) (1 + 1) = -2
    rw [(generalizedTau_succ_eq_partition_sum 2 (by decide) 1).1]
    norm_num [Nat.choose]
  rw [hτ]
  norm_num [Nat.choose, Nat.odd_iff, Int.ModEq]

-- At k = 1 the same partition contributes -1 and passes the frequency filter.
example : generalizedTau 1 2 ≡
    ((Finset.univ.filter fun p : Nat.Partition 1 => ∀ i ∈ p.parts,
      p.parts.count i ∈ (Finset.Icc 1 1).filter (fun a => Odd ((1 : ℕ).choose a))).card : ℤ)
    [ZMOD 2] := by
  have hτ : generalizedTau 1 2 = -1 := by
    change generalizedTau ((1 : ℕ) : ℤ) (1 + 1) = -1
    rw [(generalizedTau_succ_eq_partition_sum 1 (by decide) 1).1]
    norm_num
  rw [hτ]
  norm_num [Nat.odd_iff, Int.ModEq]

-- The client also covers the empty partition.
example : generalizedTau 2 1 ≡
    ((Finset.univ.filter fun p : Nat.Partition 0 => ∀ i ∈ p.parts,
      p.parts.count i ∈ (Finset.Icc 1 2).filter (fun a => Odd ((2 : ℕ).choose a))).card : ℤ)
    [ZMOD 2] :=
  generalizedTau_succ_modEq_card_frequency_two 2 (by decide) 0

end MathlibExtTest.NumberTheory.GeneralizedTauPartitionSum
