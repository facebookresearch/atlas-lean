/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerPolynomialFormulasAppell
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.NormNum

namespace MathlibExt.NumberTheory.EulerPolynomialFormulasWanted

open Polynomial

local notation "S" => (PowerSeries.X + PowerSeries.C (2 : ℂ))

-- For S(t) = t + 2, the index shift at n = 0 gives 1 on both sides.
example : powerSeriesOp S X - X * powerSeriesOp S 1 = 1 ∧
    powerSeriesOp (PowerSeries.derivative S) (1 : ℂ[X]) = 1 := by
  constructor
  · rw [powerSeriesOp_X, powerSeriesOp_one]
    simp [PowerSeries.coeff_one_X]
  · simp [PowerSeries.derivative_X_add_C, powerSeriesOp_one]

private theorem constantCoeff_rescale (a : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.rescale a f),
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

-- At X = 4, scaling by 2 at n = 1 gives 17 on both sides.
example : ((powerSeriesOp S X).comp (C 2 * X)).eval 4 = 17 ∧
    ((2 : ℂ) • powerSeriesOp (PowerSeries.rescale (2 : ℂ)⁻¹ S) X).eval 4 = 17 := by
  constructor
  · norm_num [powerSeriesOp_X, PowerSeries.coeff_one_X, eval_comp]
  · norm_num [powerSeriesOp_X, constantCoeff_rescale, PowerSeries.coeff_one_X,
      eval_smul, smul_eq_mul]

-- At X = 4, signed reflection about X = 1 at n = 1 gives 3 on both sides.
example : ((-1 : ℂ) • (powerSeriesOp S X).comp (C 2 - X)).eval 4 = 3 ∧
    (powerSeriesOp (PowerSeries.rescale (-2) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (-1) S) X).eval 4 = 3 := by
  constructor
  · norm_num [powerSeriesOp_X, PowerSeries.coeff_one_X, eval_smul, smul_eq_mul, eval_comp]
  · rw [powerSeriesOp_X, PowerSeries.coeff_one_mul]
    norm_num [constantCoeff_rescale, PowerSeries.coeff_one_X]

-- Use the public reflection formula at a concrete nonzero scale and an even degree.
example : (powerSeriesOp S (X ^ 2)).comp (C 2 - X) =
    powerSeriesOp (PowerSeries.rescale (-2) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (-1) S) (X ^ 2) := by
  simpa only [neg_sq, one_pow, one_smul] using
    (powerSeriesOp_appell_identities S 2 (by norm_num) 2).2.2

end MathlibExt.NumberTheory.EulerPolynomialFormulasWanted
