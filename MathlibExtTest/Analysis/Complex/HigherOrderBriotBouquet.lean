/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HigherOrderBriotBouquet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! # Regression tests for the third-order Briot–Bouquet counterexample -/

open Complex MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted
open scoped Real

private noncomputable def testOmega : ℂ := exp ((↑(2 * π / 3) : ℂ) * I)

private noncomputable def testSolution (z : ℂ) : ℂ := exp z + exp (testOmega * z)

-- Evaluate the third derivative at the origin; both terms contribute 1.
example : iteratedDeriv 3 testSolution 0 = 2 := by
  have hcube : testOmega ^ 3 = 1 := by
    rw [testOmega, ← exp_nat_mul, Nat.cast_ofNat]
    convert exp_two_pi_mul_I using 2
    push_cast
    ring
  have hω : ContDiffAt ℂ 3 (fun z : ℂ => exp (testOmega * z)) 0 := by fun_prop
  change iteratedDeriv 3 (fun z => exp z + exp (testOmega * z)) 0 = 2
  rw [iteratedDeriv_fun_add contDiff_exp.contDiffAt hω, iteratedDeriv_cexp_const_mul, hcube,
    iteratedDeriv_eq_iterate, iter_deriv_exp]
  norm_num

-- The actual class includes the exponential via the nonzero scale 1 and the quotient X/1.
example : IsInClassW Complex.exp := by
  apply IsInClassW.of_rational_exp 1 one_ne_zero Polynomial.X 1 one_ne_zero
  intro z _
  simp

-- The constant has the two independent periods 1 and I.
example : IsInClassW (fun _ : ℂ => (1 : ℂ)) := by
  apply IsInClassW.of_periods 1 I _ (fun _ => rfl) (fun _ => rfl)
  simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent

-- The prescribed denominator vanishes at zero. The guarded rational witness is valid,
-- whereas requiring equality with the totalized quotient at every point is false.
example : IsInClassW (fun z : ℂ => z + 1) ∧
    ¬ ∀ z : ℂ, z + 1 = ((Polynomial.X * (Polynomial.X + 1) : Polynomial ℂ).eval z) /
      (Polynomial.X : Polynomial ℂ).eval z := by
  constructor
  · apply IsInClassW.of_rational (Polynomial.X * (Polynomial.X + 1)) Polynomial.X
      Polynomial.X_ne_zero
    intro z hz
    simp only [Polynomial.eval_X] at hz
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact (eq_div_iff hz).2 (mul_comm _ _)
  · intro h
    have hz := h 0
    norm_num at hz

example : ¬ entireSolutionsInClassW := entireSolutionsInClassW_refuted
