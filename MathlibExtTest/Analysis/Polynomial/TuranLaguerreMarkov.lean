/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.TuranLaguerreMarkov
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TuranLaguerreMarkovTest
open Polynomial Real MeasureTheory Set

private noncomputable def L (p : ℝ[X]) := √(∫ x in Ioi (0 : ℝ), exp (-x) * p.eval x ^ 2)

-- Degree one gives the constant 1, not its square or an unnormalized integral.
example (p : ℝ[X]) (hd : p.natDegree ≤ 1) : L p.derivative ≤ L p := by
  have h := (turan_laguerre_markov 1 (by decide)).1 p hd
  norm_num [Real.sin_pi_div_six] at h; exact h

-- Check the sharp degree-one example X−1 by integrating its square directly.
example : L (X - 1) = 1 ∧ L (derivative (X - 1)) = 1 := by
  let f (m : ℕ) (x : ℝ) := exp (-x) * x ^ m
  have int (m : ℕ) : IntegrableOn (f m) (Ioi 0) := by
    have hm : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [f, mul_comm] using integrableOn_rpow_mul_exp_neg_rpow hm (by norm_num : (0 : ℝ) < 1)
  have val (m : ℕ) : (∫ x in Ioi 0, f m x) = m.factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]; simp [f]
  have e (x : ℝ) : exp (-x) * (x - 1) ^ 2 = (f 2 x - 2 * f 1 x) + f 0 x := by simp [f]; ring
  constructor
  · simp only [L, eval_sub, eval_X, eval_one, e]
    have hi : IntegrableOn (fun x ↦ f 2 x - 2 * f 1 x) (Ioi 0) := (int 2).sub ((int 1).const_mul 2)
    rw [integral_add hi (int 0),
      integral_sub (int 2) ((int 1).const_mul 2), integral_const_mul, val, val, val]; norm_num
  · have h := val 0; simp [f] at h; simp [L, h]

-- At degree two the claimed sharpness provides an actual quadratic of positive norm.
example : ∃ p : ℝ[X], p.natDegree = 2 ∧ 0 < L p ∧
    L p.derivative = (1 / (2 * sin (π / 10))) * L p := by
  have h := (turan_laguerre_markov 2 (by decide)).2
  norm_num [L] at h ⊢; exact h

end TuranLaguerreMarkovTest
