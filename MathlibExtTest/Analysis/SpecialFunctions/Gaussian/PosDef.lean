/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gaussian.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! Tests for `MathlibExt.Analysis.SpecialFunctions.Gaussian.PosDef`. -/

@[expose] public section

open Matrix MeasureTheory
open scoped Real

-- For `y = 1`: `∫_{ℝ^g} exp(-2π |p|²) dp = 2^{-g/2}`.
example (g : ℕ) :
    ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℝ) *ᵥ p)) =
      (2 : ℝ) ^ (-(g : ℝ) / 2) := by
  rw [Matrix.PosDef.one.integral_exp_neg_two_pi_dotProduct_mulVec, det_smul, det_one, mul_one,
    Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

-- When `det(2y) = 1`, the integral is `1`.
example {g : ℕ} {y : Matrix (Fin g) (Fin g) ℝ} (hy : y.PosDef) (hdet : ((2 : ℝ) • y).det = 1) :
    ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p)) = 1 := by
  rw [hy.integral_exp_neg_two_pi_dotProduct_mulVec, hdet, Real.one_rpow, inv_one]

end
