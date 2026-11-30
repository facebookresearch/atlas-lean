/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.WellKnown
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
