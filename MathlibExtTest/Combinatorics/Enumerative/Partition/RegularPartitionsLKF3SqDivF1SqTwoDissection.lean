/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3SqDivF1SqTwoDissection

/-!
# Tests for the 2-dissection of `f₃² / f₁²`

These tests recover the quotient identity using unit denominators and check the
nonzero degree-one coefficient of the shifted term.

Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 9 (`jis-2025-25.6.1-lem-9`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

namespace RegularPartitionsLKF3SqDivF1SqTwoDissection

open MetaMathlibExt PowerSeries

local notation "𝔣" => qEulerProduct

example :
    𝔣 3 ^ 2 * invOfUnit (𝔣 1 ^ 2) 1 =
      𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 2 * invOfUnit (𝔣 2 ^ 5 * 𝔣 8 * 𝔣 24) 1 +
        2 * X * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 * 𝔣 24 * invOfUnit (𝔣 2 ^ 4 * 𝔣 12) 1 := by
  have hD₀ := invOfUnit_mul (𝔣 1 ^ 2) 1
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have hD₁ := invOfUnit_mul (𝔣 2 ^ 5 * 𝔣 8 * 𝔣 24) 1
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have hD₂ := invOfUnit_mul (𝔣 2 ^ 4 * 𝔣 12) 1
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have hden : IsUnit (𝔣 1 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24) :=
    isUnit_iff_constantCoeff.mpr (by
      simp (disch := decide) [constantCoeff_qEulerProduct])
  apply hden.mul_left_inj.mp
  linear_combination (norm := ring) f3_sq_div_f1_sq_two_dissection +
    𝔣 3 ^ 2 * (𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24) * hD₀ -
    (𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 2) * (𝔣 1 ^ 2 * 𝔣 12) * hD₁ -
    (2 * X * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 * 𝔣 24) * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 8 * 𝔣 24) * hD₂

example :
    coeff 1 (𝔣 3 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24 -
      𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 3) = 2 := by
  let F := 2 * 𝔣 1 ^ 2 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 ^ 2 * 𝔣 24 ^ 2
  have h : 𝔣 3 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24 -
      𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 3 = X ^ 1 * F := by
    rw [f3_sq_div_f1_sq_two_dissection]
    dsimp [F]
    ring
  rw [h, coeff_X_pow_mul F 1 0, coeff_zero_eq_constantCoeff]
  simp (disch := decide) [F, constantCoeff_qEulerProduct, map_ofNat]

end RegularPartitionsLKF3SqDivF1SqTwoDissection

end MathlibExtTest.Combinatorics.Enumerative.Partition
