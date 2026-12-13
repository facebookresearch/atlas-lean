/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductTwoSquareIdentity

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductTwoSquareIdentity

local notation "𝔣" => qEulerProduct

-- Restoring the unit denominator `f₄` recovers the quotient form of the identity.
example :
    𝔣 2 ^ 2 * invOfUnit (𝔣 4) 1 =
      1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n) := by
  have cancel : invOfUnit (𝔣 4) 1 * 𝔣 4 = 1 :=
    invOfUnit_mul _ _ (constantCoeff_qEulerProduct (by decide))
  have unit : IsUnit (𝔣 4) :=
    isUnit_iff_constantCoeff.mpr
      ((constantCoeff_qEulerProduct (by decide : 1 ≤ 4)) ▸ isUnit_one)
  apply unit.mul_left_inj.mp
  linear_combination qEulerProduct_two_square_identity + 𝔣 2 ^ 2 * cancel

-- The identity determines the degree-two coefficient of `f₂²`: the theta factor
-- contributes `-2` in degree two while `f₄` is `1` in degree zero and `0` below degree four.
example : PowerSeries.coeff 2 (𝔣 2 ^ 2) = -2 := by
  have hU0 : PowerSeries.coeff 0 (positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 0 := by
    simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
    have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [hI, Finset.sum_empty]
  have hU1 : PowerSeries.coeff 1 (positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 0 := by
    simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
    decide
  have hU2 : PowerSeries.coeff 2 (positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = -1 := by
    simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
    decide
  have h2U : ∀ n, PowerSeries.coeff n (2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) =
      2 * PowerSeries.coeff n (positiveUnilateralSeries (fun n => 2 * n ^ 2)
        (fun n => (-1 : ℤ) ^ n)) := fun n => by
    rw [two_mul (positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)),
      map_add]
    ring
  have hS0 : PowerSeries.coeff 0 (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 1 := by
    rw [map_add, h2U, hU0, PowerSeries.coeff_one]
    norm_num
  have hS1 : PowerSeries.coeff 1 (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 0 := by
    rw [map_add, h2U, hU1, PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    norm_num
  have hS2 : PowerSeries.coeff 2 (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = -2 := by
    rw [map_add, h2U, hU2, PowerSeries.coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  have hf40 : PowerSeries.coeff 0 (𝔣 4) = 1 := by
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_qEulerProduct]
  have hf41 : PowerSeries.coeff 1 (𝔣 4) = 0 := by
    rw [qEulerProduct_eq_expand 4 (by decide)]
    exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide : ¬ 4 ∣ 1)
  have hf42 : PowerSeries.coeff 2 (𝔣 4) = 0 := by
    rw [qEulerProduct_eq_expand 4 (by decide)]
    exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide : ¬ 4 ∣ 2)
  have h := congrArg (PowerSeries.coeff 2) qEulerProduct_two_square_identity
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  norm_num [hf40, hf41, hf42, hS0, hS1, hS2] at h
  exact h

end MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductTwoSquareIdentity
