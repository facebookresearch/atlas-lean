/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.DubininTuran
import Mathlib.Tactic.NormNum

namespace DubininTuranTest
open Polynomial

-- A double root at zero and a nonmonic polynomial, evaluated at a nonreal unit point.
-- The coefficient term raises the lower bound from 1 to 3/2.
example : let p : ℂ[X] := C 2 * X ^ 2
    (3 : ℝ) / 2 ≤ (Complex.I * p.derivative.eval Complex.I / p.eval Complex.I).re := by
  let p : ℂ[X] := C 2 * X ^ 2
  have deg : p.natDegree = 2 := by simp [p, natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0)]
  have roots (w : ℂ) (hw : w ∈ p.roots) : ‖w‖ ≤ 1 := by
    rw [show p.roots = 2 • ({0} : Multiset ℂ) by
      dsimp only [p]; rw [roots_C_mul _ (by norm_num : (2 : ℂ) ≠ 0), roots_X_pow]] at hw
    aesop
  have nz : p.eval Complex.I ≠ 0 := by norm_num [p, Complex.I_sq]
  have h := dubinin_turan p (by omega) roots Complex.I Complex.norm_I nz
  have lc : p.leadingCoeff = 2 := by simp [p, leadingCoeff_mul]
  have c0 : p.coeff 0 = 0 := by simp [p, coeff_zero_eq_eval_zero]
  rw [deg, lc, c0] at h; norm_num at h; exact h

-- Strict gain at an intermediate coefficient ratio, with equality rather than merely a bound.
example : let p : ℂ[X] := (X + C 1) * (X + C (1 / 2 : ℂ))
    (p.derivative.eval 1 / p.eval 1).re = 7 / 6 := by
  have h := (dubinin_turan_sharp 1 (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2
  convert h using 1 <;> norm_num

-- When the root moduli are all one the correction disappears. At the root itself
-- Lean's totalized division gives zero, so the nonvanishing hypothesis cannot be dropped.
example : let p : ℂ[X] := (X + C 1) ^ 2 * (X + C 1)
    (p.derivative.eval 1 / p.eval 1).re = 3 / 2 ∧
      ¬ (3 / 2 : ℝ) ≤ ((-1 : ℂ) * p.derivative.eval (-1) / p.eval (-1)).re := by
  have h := (dubinin_turan_sharp 2 1 (by norm_num) (by norm_num)).2.2.2.2.2
  constructor
  · norm_num at h ⊢; exact h
  · norm_num

end DubininTuranTest
