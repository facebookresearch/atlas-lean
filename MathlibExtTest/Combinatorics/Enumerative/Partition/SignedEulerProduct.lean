/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

open PowerSeries MetaMathlibExt

-- Recover the source's quotient using the inverse of the denominator with constant term one.
example : rescale (-1) (qEulerProduct 1) =
    qEulerProduct 2 ^ 3 * invOfUnit (qEulerProduct 1 * qEulerProduct 4) 1 := by
  have h : constantCoeff (qEulerProduct 1 * qEulerProduct 4) = (1 : ℤˣ) := by
    simp [constantCoeff_qEulerProduct (k := 1) (by decide),
      constantCoeff_qEulerProduct (k := 4) (by decide)]
  rw [← rescale_neg_one_qEulerProduct_identity, mul_assoc (rescale _ _), mul_assoc,
    mul_invOfUnit _ _ h, mul_one]

local notation "𝔣" => qEulerProduct

private lemma coeff_two_mul (F G : ℤ⟦X⟧) :
    coeff 2 (F * G) = coeff 0 F * coeff 2 G + coeff 1 F * coeff 1 G + coeff 2 F * coeff 0 G := by
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [coeff_mul, h]
  norm_num [add_assoc]

-- Modulo X³, f₁ = 1 - X - X², f₂ = 1 - X², and each other factor is 1.
-- The degree-two terms on the right contribute −3 and −1; on the left f₂⁴ contributes −4.
example :
    coeff 2 (𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2) = -4 ∧
    coeff 2 (𝔣 1 * 𝔣 3 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 +
      X * (𝔣 1 * 𝔣 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) = -4 := by
  have hz (d k : ℕ) (hd : 0 < d) (hdk : d < k) : coeff d (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega),
      coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt hd hdk)]
  have hp₁ : coeff 1 (pentagonalSeries ℤ) = -1 := by
    have h := coeff_pentagonalSeries_pentagonal (R := ℤ) 1
    rw [show pentagonal 1 = 1 by norm_num [pentagonal_def]] at h
    exact h.trans (by decide)
  have hp₂ : coeff 2 (pentagonalSeries ℤ) = -1 := by
    have h := coeff_pentagonalSeries_pentagonal (R := ℤ) (-1)
    rw [show pentagonal (-1) = 2 by norm_num [pentagonal_def]] at h
    exact h.trans (by decide)
  have hf₁₁ : coeff 1 (𝔣 1) = -1 := qEulerProduct_one ▸ hp₁
  have hf₁₂ : coeff 2 (𝔣 1) = -1 := qEulerProduct_one ▸ hp₂
  have hf₂₂ : coeff 2 (𝔣 2) = -1 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero]
    exact (coeff_expand_mul 2 two_ne_zero _ 1).trans hp₁
  constructor <;>
    norm_num [pow_succ, coeff_two_mul, coeff_one_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_succ_X_mul, constantCoeff_qEulerProduct, hz, hf₁₁, hf₁₂, hf₂₂]

-- As a client, extract the coefficient of X from the proved dissection.
example :
    coeff 1 (𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2) =
    coeff 1 (𝔣 1 * 𝔣 3 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6) +
    coeff 0 (𝔣 1 * 𝔣 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
  simpa only [map_add, mul_assoc, coeff_succ_X_mul] using
    congrArg (coeff 1) one_div_f1_f3_two_dissection
