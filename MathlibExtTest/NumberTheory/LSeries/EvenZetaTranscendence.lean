/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LSeries.EvenZetaTranscendence

/-! # Tests for transcendence of positive even zeta values -/

example : Transcendental ℚ (Real.pi ^ 2 / 6) := by
  have htwo : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    simpa only [push_cast] using riemannZeta_two
  simpa only [Nat.cast_one, mul_one, htwo, Complex.ofReal_re] using
    (transcendental_riemannZeta_two_mul_nat (m := 1) (by decide))

example : Irrational (Real.pi ^ 4 / 90) := by
  have hfour : riemannZeta 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
    simpa only [push_cast] using riemannZeta_four
  have harg : (2 : ℂ) * (↑(2 : ℕ) : ℂ) = 4 := by norm_num
  simpa only [harg, hfour, Complex.ofReal_re] using
    (irrational_riemannZeta_two_mul_nat (m := 2) (by decide))

example : ((riemannZeta 2).re : ℂ) = riemannZeta 2 := by
  simpa only [Nat.cast_one, mul_one] using (ofReal_re_riemannZeta_two_mul_nat (m := 1) (by decide))

example : Polynomial.aeval (riemannZeta 2).re (Polynomial.X - Polynomial.C (3 / 2 : ℚ)) ≠ 0 := by
  simpa only [Nat.cast_one, mul_one] using
    (aeval_riemannZeta_two_mul_nat_ne_zero (m := 1) (by decide)
      (Polynomial.X_sub_C_ne_zero (3 / 2 : ℚ)))

-- The positivity hypothesis cannot be dropped: the continued value at zero is rational.
example : ¬ Transcendental ℚ (riemannZeta 0).re := by
  have hzero : riemannZeta 0 = (((-1 / 2 : ℚ) : ℝ) : ℂ) := by
    simpa only [push_cast, Rat.cast_div] using riemannZeta_zero
  rw [hzero, Complex.ofReal_re]
  exact fun h ↦ h (isAlgebraic_ratCast ℚ (-1 / 2))
