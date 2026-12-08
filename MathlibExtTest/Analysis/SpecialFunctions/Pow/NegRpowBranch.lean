/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Pow.NegRpowBranch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for negative real power branches

The exact signature is checked for arbitrary integer branches. Concrete derivatives distinguish
signed branch indices, retain the real logarithmic term, and cover noninteger and negative inputs.
-/

open MetaMathlibExt

example : ∀ (lam : ℝ) (_hlam : lam < 0) (m : ℤ) (x : ℝ),
    HasDerivAt
      (fun y : ℝ => (((-lam) ^ y : ℝ) : ℂ) * Complex.exp (Real.pi * (2 * m + 1) * y * Complex.I))
      ((((-lam) ^ x : ℝ) : ℂ) * Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I) *
        (Real.pi * (2 * m + 1) * Complex.I + Real.log (-lam))) x :=
  hasDerivAt_neg_rpow_branch

private noncomputable abbrev branch (lam : ℝ) (m : ℤ) (y : ℝ) : ℂ :=
  (((-lam) ^ y : ℝ) : ℂ) * Complex.exp (Real.pi * (2 * m + 1) * y * Complex.I)

private theorem deriv_branch_zero (lam : ℝ) (hlam : lam < 0) (m : ℤ) :
    deriv (branch lam m) 0 = Real.pi * (2 * m + 1) * Complex.I + Real.log (-lam) := by
  simpa only [branch, Real.rpow_zero, Complex.ofReal_one, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul] using
    (hasDerivAt_neg_rpow_branch lam hlam m 0).deriv

example : deriv (branch (-1) 0) 0 = (Real.pi : ℂ) * Complex.I := by
  rw [deriv_branch_zero (-1) (by norm_num) 0]
  norm_num

example : deriv (branch (-1) (-1)) 0 = -(Real.pi : ℂ) * Complex.I := by
  rw [deriv_branch_zero (-1) (by norm_num) (-1)]
  norm_num

example : deriv (branch (-1) 1) 0 = 3 * (Real.pi : ℂ) * Complex.I := by
  rw [deriv_branch_zero (-1) (by norm_num) 1]
  norm_num
  ring

example : deriv (branch (-1) (-2)) 0 = -3 * (Real.pi : ℂ) * Complex.I := by
  rw [deriv_branch_zero (-1) (by norm_num) (-2)]
  norm_num
  ring

example (m : ℤ) : (deriv (branch (-4) m) 0).re = Real.log 4 := by
  rw [deriv_branch_zero (-4) (by norm_num) m, Complex.add_re, Complex.ofReal_re]
  simp [Complex.mul_re]

example (m : ℤ) : (deriv (branch (-4) m) 0).im = Real.pi * (2 * m + 1) := by
  rw [deriv_branch_zero (-4) (by norm_num) m, Complex.add_im, Complex.ofReal_im]
  simp [Complex.mul_im]

example (m : ℤ) : (deriv (branch (-(1 / 4 : ℝ)) m) 0).re = -Real.log 4 := by
  rw [deriv_branch_zero (-(1 / 4 : ℝ)) (by norm_num) m, Complex.add_re, Complex.ofReal_re]
  simp [Complex.mul_re]

example : deriv (branch (-1) 0) (1 / 2) = -(Real.pi : ℂ) := by
  have hangle :
      Real.pi * (2 * (0 : ℤ) + 1) * (1 / 2 : ℝ) * Complex.I =
        (Real.pi : ℂ) / 2 * Complex.I := by
    norm_num
    ring
  unfold branch
  refine (hasDerivAt_neg_rpow_branch (-1) (by norm_num) 0 (1 / 2)).deriv.trans ?_
  rw [hangle, Complex.exp_pi_div_two_mul_I]
  norm_num
  calc
    Complex.I * ((Real.pi : ℂ) * Complex.I) =
        (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
    _ = -(Real.pi : ℂ) := by rw [Complex.I_mul_I]; simp

example : deriv (branch (-1) (-1)) (-1) = (Real.pi : ℂ) * Complex.I := by
  have hangle :
      Real.pi * (2 * (-1 : ℤ) + 1) * (-1 : ℝ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by
    norm_num
  unfold branch
  refine (hasDerivAt_neg_rpow_branch (-1) (by norm_num) (-1) (-1)).deriv.trans ?_
  rw [hangle, Complex.exp_pi_mul_I]
  norm_num
