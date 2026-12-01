/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardCatalanLucasV
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula

open PowerSeries MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

local notation "distinctParams" => (⟨3, 2, by decide⟩ : LucasSequenceParams)
local notation "doubleParams" => (⟨2, 1, by decide⟩ : LucasSequenceParams)

private theorem coeff_two_lhs (F : PowerSeries ℚ) :
    coeff 2 (2 * (1 - X * F) ^ 2) = 2 * (constantCoeff F ^ 2 - 2 * coeff 1 F) := by
  have h : (1 - X * F) ^ 2 = 1 - 2 * (X * F) + X ^ 2 * F ^ 2 := by ring
  rw [h, coeff_ofNat_mul, map_add, map_sub, coeff_ofNat_mul, coeff_succ_X_mul,
    coeff_X_pow_mul (F ^ 2) 2 0, coeff_zero_eq_constantCoeff_apply, map_pow]
  norm_num [coeff_one]
  ring

-- Distinct roots 1 and 2: the Catalan–Lucas series starts 3 + 5 X.
example (S : PowerSeries ℚ) (hS0 : constantCoeff S = 1)
    (hS : S ^ 2 = 1 - C 12 * X + C 32 * X ^ 2) :
    coeff 2 (2 * (1 - X * mk (fun n => (catalan n : ℚ) *
      (lucasV distinctParams (n + 1) : ℚ))) ^ 2) = -2 ∧
    coeff 2 (1 - C 6 * X + S) = -2 := by
  have hV := (lucas_binet_formulas_of_field distinctParams (1 : ℚ) 2
    (by change (1 : ℚ) + 2 = (3 : ℤ); norm_num)
    (by change (1 : ℚ) * 2 = (2 : ℤ); norm_num)).1 (by norm_num)
  have hV1 : (lucasV distinctParams 1 : ℚ) = 3 := by
    convert (hV 1).2 using 1; norm_num
  have hV2 : (lucasV distinctParams 2 : ℚ) = 5 := by
    convert (hV 2).2 using 1; norm_num
  constructor
  · rw [coeff_two_lhs]
    norm_num [constantCoeff_mk, coeff_mk, catalan_zero, catalan_one, hV1, hV2]
  · have h1 := congrArg (coeff 1) hS
    norm_num [coeff_one_pow, hS0, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X,
      coeff_X_pow] at h1
    have hS1 : coeff 1 S = -6 := by linarith
    have h2 := congrArg (coeff 2) hS
    have hAnti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [pow_two, coeff_mul, hAnti] at h2
    norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, hS0, hS1, map_add,
      map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow] at h2
    norm_num [map_add, map_sub, coeff_one, coeff_C_mul, coeff_X]
    linarith

-- The repeated root 1 gives V₁ = V₂ = 2, so the quadratic coefficient is zero.
example : coeff 2 (2 * (1 - X * mk (fun n => (catalan n : ℚ) *
      (lucasV doubleParams (n + 1) : ℚ))) ^ 2) = 0 ∧
    coeff 2 (1 - C 4 * X + (1 - C 4 * X) : PowerSeries ℚ) = 0 := by
  have hV := (lucas_binet_formulas_of_field doubleParams (1 : ℚ) 1
    (by change (1 : ℚ) + 1 = (2 : ℤ); norm_num)
    (by change (1 : ℚ) * 1 = (1 : ℤ); norm_num)).2 rfl
  have hV1 : (lucasV doubleParams 1 : ℚ) = 2 := by
    convert (hV 1).2 using 1; norm_num
  have hV2 : (lucasV doubleParams 2 : ℚ) = 2 := by
    convert (hV 2).2 using 1; norm_num
  constructor
  · rw [coeff_two_lhs]
    norm_num [constantCoeff_mk, coeff_mk, catalan_zero, catalan_one, hV1, hV2]
  · norm_num [map_add, map_sub, coeff_one, coeff_C_mul, coeff_X]

-- A client applies the public identity to an explicit normalized square root.
example : 2 * (1 - X * mk (fun n => (catalan n : ℚ) *
      (lucasV doubleParams (n + 1) : ℚ))) ^ 2 =
    1 - C 4 * X + (1 - C 4 * X) := by
  have hS0 : constantCoeff (1 - C 4 * X : PowerSeries ℚ) = 1 := by simp
  have hS : (1 - C 4 * X : PowerSeries ℚ) ^ 2 = 1 - C 8 * X + C 16 * X ^ 2 := by
    simp only [map_ofNat]
    ring
  have hp : 2 * ((doubleParams).p : ℚ) = 4 := by norm_num
  simpa only [hp] using catalan_mul_lucasV_succ_powerSeries doubleParams (1 - C 4 * X) hS0
    (by convert hS using 2 <;> norm_num)
