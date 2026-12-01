/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageDegenerateSecondOrderSums

open MetaMathlibExt

private def params : LucasSequenceParams := ⟨-1, 1, by decide⟩

-- Three steps return the initial pair. The independent three-term sum identity supplies
-- the exact block sums, including for arbitrary initial data, rather than just congruences.
private theorem threeBlockChecks (j : ℕ) (hj : 0 < j) :
    3 * j ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (3 * j) ∧
    (∑ i ∈ Finset.Icc 1 (3 * j), lucasU params i) = 0 ∧
    ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      (∑ i ∈ Finset.Icc 1 (3 * j), w i) = 0 := by
  have hu₃ : lucasU params 3 = 0 :=
    (lucasU_eq_sum_choose params (r := 3) (by decide)).trans (by decide)
  have hu₄ : lucasU params 4 = 1 :=
    (lucasU_eq_sum_choose params (r := 4) (by decide)).trans (by decide)
  have hperiod : lucasUPeriod params (3 * j) ∣ 3 :=
    (lucasU_period_dvd_iff_return params (3 * j) 3).mpr (by simp [hu₃, hu₄])
  obtain ⟨hzero, hone⟩ := (lucasU_period_dvd_iff_return params (3 * j) (3 * j)).mp
    (hperiod.trans (dvd_mul_right 3 j))
  have hsum (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
      (∑ i ∈ Finset.Icc 1 (3 * j), w i) = 0 := by
    apply degenerate_secondOrder_sums.2.2.2.2.1
    simpa only [params, neg_one_mul, one_mul] using hw
  have hU := hsum _ (lucasU_add_two params)
  have hUShift := hsum (fun k => lucasU params (k + 1)) (fun k => by
    rw [show k + 2 + 1 = k + 1 + 2 by omega]
    exact lucasU_add_two params (k + 1))
  have hdvd : ((3 * j : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (3 * j), lucasU params i := by
    rw [hU]
    exact dvd_zero _
  refine ⟨?_, ?_, hU, hsum⟩
  · exact (mem_lucasAverageSet_iff_return_and_dvd_sum params _).mpr
      ⟨Nat.mul_pos (by decide) hj, by simp [params, isCoprime_one_right], hzero, hone, hdvd⟩
  · exact (lucasAllAveragesIntegral_iff_dvd_lucas_sums params _).mpr
      ⟨hdvd, by rw [hUShift]; exact dvd_zero _⟩

-- The moduli share a prime factor and neither divides the other. In particular the lcm
-- is 18, not the product 54. The block of length 12 is a proper multiple of the first modulus.
example : (6 : ℕ) ∣ 12 ∧ Nat.lcm 6 9 = 18 ∧
    6 ∈ lucasAverageSet params ∧ 9 ∈ lucasAverageSet params ∧ 18 ∈ lucasAverageSet params ∧
    lucasAllAveragesIntegral params 6 ∧ lucasAllAveragesIntegral params 9 ∧
    lucasAllAveragesIntegral params 18 ∧
    (∑ i ∈ Finset.Icc 1 12, lucasU params i) = 0 ∧
    ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      (∑ i ∈ Finset.Icc 1 12, w i) = 0 := by
  obtain ⟨h₆, a₆, _, _⟩ := threeBlockChecks 2 (by decide)
  obtain ⟨h₉, a₉, _, _⟩ := threeBlockChecks 3 (by decide)
  obtain ⟨h₁₈, a₁₈, _, _⟩ := threeBlockChecks 6 (by decide)
  obtain ⟨_, _, u₁₂, w₁₂⟩ := threeBlockChecks 4 (by decide)
  exact ⟨by decide, by decide, h₆, h₉, h₁₈, a₆, a₉, a₁₈, u₁₂, w₁₂⟩

-- Zero is a multiple too, and contributes an empty sum for every starting pair.
example : (6 : ℕ) ∣ 0 ∧
    (∑ i ∈ Finset.Icc 1 0, lucasU params i) = 0 ∧
    ∀ w : ℕ → ℤ, (∑ i ∈ Finset.Icc 1 0, w i) = 0 :=
  ⟨dvd_zero _, by simp, fun _ => by simp⟩

example : (6 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 12, lucasU params i ∧
    18 ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params 18 := by
  obtain ⟨hU, hlcm, _, _, havg, _⟩ := lcm_mem_lucasAverageSet params 6 9 12
    (threeBlockChecks 2 (by decide)).1 (threeBlockChecks 3 (by decide)).1 (by decide)
  rw [show Nat.lcm 6 9 = 18 by decide] at hlcm havg
  exact ⟨hU, hlcm, havg⟩
