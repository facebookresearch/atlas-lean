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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regression tests for the third-order Briot–Bouquet counterexample -/

open Complex MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted
open scoped Real

private noncomputable def testOmega : ℂ := exp ((↑(2 * π / 3) : ℂ) * I)

private noncomputable def testSolution (z : ℂ) : ℂ := exp z + exp (testOmega * z)

private theorem testOmega_im_pos : 0 < testOmega.im := by
  rw [testOmega, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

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

-- The basic period of the first exponential is not a period of the sum.
example : ¬ Function.Periodic testSolution (2 * π * I) := by
  intro h
  have hv := h 0
  simp only [testSolution, zero_add, exp_two_pi_mul_I, mul_zero, exp_zero, add_right_inj] at hv
  have hre : (testOmega * (2 * π * I)).re = 0 :=
    (norm_exp_eq_iff_re_eq (y := 0)).1 (by rw [hv, exp_zero])
  simp [mul_re, mul_im] at hre
  exact testOmega_im_pos.ne' hre

-- The two exponentials cancel at the first odd half-turn of their ratio, but not at zero.
example : testSolution ((π * I) / (1 - testOmega)) = 0 ∧ testSolution 0 = 2 := by
  have hd : (1 - testOmega : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    exact testOmega_im_pos.ne' (by simpa using he.symm)
  let z : ℂ := (π * I) / (1 - testOmega)
  have hmul : (1 - testOmega) * z = π * I := mul_div_cancel₀ _ hd
  have hz : z = π * I + testOmega * z := by
    rw [sub_mul, one_mul] at hmul
    linear_combination hmul
  refine ⟨?_, by norm_num [testSolution]⟩
  change exp z + exp (testOmega * z) = 0
  conv_lhs => arg 1; rw [hz, exp_add, exp_pi_mul_I]
  simp

-- At ±πi the exponential arguments coincide away from the denominator's zeros, but the
-- second term of the solution has different norms. This rules out this exponential quotient.
example (P Q : Polynomial ℂ) (hQ : Q.eval (-1) ≠ 0) :
    ¬ ∀ z : ℂ, Q.eval (exp z) ≠ 0 → testSolution z = P.eval (exp z) / Q.eval (exp z) := by
  intro h
  have hplus := h (π * I) (by rwa [exp_pi_mul_I])
  have hminus := h (-(π * I)) (by rwa [exp_neg_pi_mul_I])
  rw [exp_pi_mul_I] at hplus
  rw [exp_neg_pi_mul_I] at hminus
  have he := hplus.trans hminus.symm
  simp only [testSolution, exp_pi_mul_I, exp_neg_pi_mul_I, add_right_inj] at he
  have hre := norm_exp_eq_iff_re_eq.mp (congrArg norm he)
  simp [mul_re] at hre
  nlinarith [mul_pos testOmega_im_pos Real.pi_pos]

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
