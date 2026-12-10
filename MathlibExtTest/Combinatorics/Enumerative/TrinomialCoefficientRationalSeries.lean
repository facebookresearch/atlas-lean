/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.TrinomialCoefficientRationalSeries

open MetaMathlibExt PowerSeries

local notation "x" => (PowerSeries.X : PowerSeries ℚ)

-- At row 2, column 2, compute the series coefficient from the geometric series.
private theorem coeff_row_two_column_two :
    coeff 4 ((1 - x + x ^ 2) ^ 2 * (1 - x)⁻¹ * (x * (1 - x)⁻¹) ^ 2) = 3 := by
  have hinv : (1 - x) * (1 - x)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hgeom : (1 - x)⁻¹ = (mk 1 : PowerSeries ℚ) := by
    calc
      _ = ((mk 1 : PowerSeries ℚ) * (1 - x)) * (1 - x)⁻¹ := by
        rw [mk_one_mul_one_sub_eq_one, one_mul]
      _ = _ := by rw [mul_assoc, hinv, mul_one]
  have hseries : (1 - x + x ^ 2) ^ 2 * (1 - x)⁻¹ * (x * (1 - x)⁻¹) ^ 2 =
      x ^ 2 * ((1 - x + x ^ 2) ^ 2 * ((mk 1 : PowerSeries ℚ) ^ (2 + 1))) := by
    rw [hgeom]
    ring
  have hnum : (1 - x + x ^ 2) ^ 2 =
      1 - C 2 * x ^ 1 + C 3 * x ^ 2 - C 2 * x ^ 3 + x ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hseries, show (4 : ℕ) = 2 + 2 by decide, coeff_X_pow_mul, mk_one_pow_eq_mk_choose_add, hnum]
  simp only [add_mul, sub_mul, mul_assoc, one_mul, map_add, map_sub, coeff_C_mul]
  norm_num [coeff_X_pow_mul', coeff_mk, Nat.choose]

-- Column 5 is past row 2: the factor `x ^ 5` forces the fourth coefficient to vanish.
example : coeff 4 ((1 - x + x ^ 2) ^ 2 * (1 - x)⁻¹ * (x * (1 - x)⁻¹) ^ 5) = 0 := by
  rw [show (1 - x + x ^ 2) ^ 2 * (1 - x)⁻¹ * (x * (1 - x)⁻¹) ^ 5 =
      x ^ 5 * ((1 - x + x ^ 2) ^ 2 * (1 - x)⁻¹ ^ 6) by ring]
  norm_num [coeff_X_pow_mul']

-- A client can recover a concrete trinomial coefficient from the independent computation.
example : trinomialCoefficient 2 2 = 3 := by
  have h : (trinomialCoefficient 2 2 : ℚ) = 3 :=
    (trinomialCoefficient_eq_coeff 2 2).trans coeff_row_two_column_two
  exact_mod_cast h

private noncomputable def riordanArgument : PowerSeries ℚ := C (-3 / 4 : ℚ) * x ^ 2

private theorem riordanArgument_zero : constantCoeff riordanArgument = 0 := by
  simp [riordanArgument]

private theorem riordanArgument_subst : HasSubst riordanArgument :=
  HasSubst.of_constantCoeff_zero' riordanArgument_zero

private noncomputable def riordanSubst : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom riordanArgument_subst

private noncomputable def riordanS : PowerSeries ℚ :=
  2 * riordanSubst (binomialSeries ℚ (1 / 2 : ℚ))

private noncomputable def riordanQ : PowerSeries ℚ := C (1 / 2 : ℚ) * (riordanS - x)

private theorem riordanS_sq : riordanS ^ 2 = 4 - 3 * x ^ 2 := by
  have square : (binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + x := by
    rw [pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one]
  have hx : riordanSubst x = riordanArgument := substAlgHom_X riordanArgument_subst
  have h := congrArg riordanSubst square
  simp only [map_pow, map_add, map_one, hx] at h
  have hr : (4 : PowerSeries ℚ) * riordanArgument = -3 * x ^ 2 := by
    calc
      _ = C (4 * (-3 / 4 : ℚ)) * x ^ 2 := by
        simp only [riordanArgument, map_mul, map_ofNat, mul_assoc]
      _ = _ := by norm_num [map_neg, map_ofNat]
  unfold riordanS
  linear_combination 4 * h + hr

private theorem riordanS_zero : constantCoeff riordanS = 2 := by
  unfold riordanS riordanSubst
  rw [coe_substAlgHom]
  simp only [map_mul, map_ofNat]
  have h := constantCoeff_subst_of_constantCoeff_zero riordanArgument_zero
    (binomialSeries ℚ (1 / 2 : ℚ))
  change constantCoeff ((binomialSeries ℚ (1 / 2 : ℚ)).subst riordanArgument) = _ at h
  rw [h]
  simp

private theorem riordanQ_sq : 2 * riordanQ ^ 2 = 2 - x ^ 2 - x * riordanS := by
  have inv2 : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← (map_ofNat (C (R := ℚ)) 2), ← map_mul]
    norm_num
  have hs : (riordanS - x) ^ 2 = 2 * (2 - x ^ 2 - x * riordanS) := by
    linear_combination riordanS_sq
  calc
    _ = ((2 : PowerSeries ℚ) * C (1 / 2 : ℚ)) * C (1 / 2 : ℚ) * (riordanS - x) ^ 2 := by
      unfold riordanQ
      ring
    _ = _ := by rw [inv2, one_mul, hs, ← mul_assoc, mul_comm (C (1 / 2 : ℚ)), inv2, one_mul]

private theorem riordanQ_zero : constantCoeff riordanQ = 1 := by
  norm_num [riordanQ, riordanS_zero]

private noncomputable def riordanAlpha : PowerSeries ℚ :=
  -2 * (2 * riordanQ + x ^ 2 * riordanS - x) *
    (riordanQ * (3 * x ^ 4 + 2 * x * riordanS - x ^ 2 - 4))⁻¹

private noncomputable def riordanBeta : PowerSeries ℚ :=
  x * (x + riordanS) * (2 * (1 - x ^ 2))⁻¹

-- The test constructs the normalized algebraic power series over ℚ. The nontrivial even entry 3
-- is checked against the independently evaluated rational series above.
example : coeff 4 (riordanAlpha * riordanBeta ^ 2) = 3 := by
  calc
    _ = (trinomialCoefficient 2 2 : ℚ) := by
      exact (trinomialCoefficient_eq_coeff_alpha_mul_beta_pow riordanS riordanQ
        riordanS_sq riordanS_zero riordanQ_sq riordanQ_zero 2 2).symm
    _ = _ := (trinomialCoefficient_eq_coeff 2 2).trans coeff_row_two_column_two

-- Going one past the support of row 2 gives zero, with the same normalized roots.
example : coeff 4 (riordanAlpha * riordanBeta ^ 5) = 0 := by
  calc
    _ = (trinomialCoefficient 2 5 : ℚ) := by
      exact (trinomialCoefficient_eq_coeff_alpha_mul_beta_pow riordanS riordanQ
        riordanS_sq riordanS_zero riordanQ_sq riordanQ_zero 2 5).symm
    _ = _ := by rw [trinomialCoefficient_zero_of_bound 2 5 (by decide), Nat.cast_zero]
