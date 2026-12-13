/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for the 2-dissection of `f₃³ / f₁`

The tests recover the quotient identity by cancelling its unit denominators and derive
the coefficient of degree one in the difference of its denominator-cleared main terms.

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999), Lemma 15.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub

local notation "𝔣" => qEulerProduct

example :
    𝔣 3 ^ 3 * invOfUnit (𝔣 1) 1 - X * 𝔣 12 ^ 3 * invOfUnit (𝔣 4) 1 =
      𝔣 4 ^ 3 * 𝔣 6 ^ 2 * invOfUnit (𝔣 2 ^ 2 * 𝔣 12) 1 := by
  have h1 := invOfUnit_mul (𝔣 1) 1 (constantCoeff_qEulerProduct (by decide))
  have h4 := invOfUnit_mul (𝔣 4) 1 (constantCoeff_qEulerProduct (by decide))
  have h212 := invOfUnit_mul (𝔣 2 ^ 2 * 𝔣 12) 1
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have hden : IsUnit (𝔣 1 * 𝔣 4 * (𝔣 2 ^ 2 * 𝔣 12)) :=
    isUnit_iff_constantCoeff.mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])
  apply hden.mul_left_inj.mp
  linear_combination f3_cube_div_f1_sub +
    𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 * h1 -
    X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 * h4 -
    𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * h212

example :
    coeff 1 (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 - 𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2) = 1 := by
  let F := 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4
  have h : 𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 - 𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 = X ^ 1 * F := by
    dsimp only [F]
    linear_combination f3_cube_div_f1_sub
  rw [h, coeff_X_pow_mul F 1 0, coeff_zero_eq_constantCoeff]
  simp (disch := decide) [F, constantCoeff_qEulerProduct]

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub
