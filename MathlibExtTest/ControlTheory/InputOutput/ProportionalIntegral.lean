/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.InputOutput.ProportionalIntegral
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.NormNum

namespace ControlTheory

open Polynomial

-- A regular loop: multiplication by the controller denominator does not change the leading term.
example : let p := negativeFeedbackCharacteristic (C (2 : ℝ)) (X + 1) 1 X
    p ≠ 0 ∧ p.degree = 2 ∧ p.leadingCoeff = 1 := by
  have hp : (C (2 : ℝ)).degree < ((X : Polynomial ℝ) + 1).degree := by
    rw [degree_add_eq_left_of_degree_lt (by simp : (1 : Polynomial ℝ).degree < X.degree)]
    norm_num [degree_C]
  have h := negativeFeedbackCharacteristic_degree hp
    (by simp : (1 : Polynomial ℝ).degree ≤ X.degree) (X_ne_zero : (X : Polynomial ℝ) ≠ 0)
  have h₁ : (1 : Polynomial ℝ).degree < (X : Polynomial ℝ).degree := by simp
  have h₂ : (1 : WithBot ℕ) + 1 = 2 := by decide
  rw [degree_mul, degree_add_eq_left_of_degree_lt h₁, degree_X, h₂, leadingCoeff_mul,
    leadingCoeff_add_of_degree_lt' h₁, leadingCoeff_X, one_mul] at h
  exact h

-- Without strict properness, constant gains 1 and -1 make the feedback denominator zero.
example : negativeFeedbackCharacteristic 1 1 (-1) 1 = 0 := by
  simp [negativeFeedbackCharacteristic]

example : (negativeFeedbackCharacteristic (C (2 : ℝ)) (X + C 1) (C 3 * X + C 1) X).IsHurwitz := by
  exact (firstOrder_pi_characteristic 1 2 3 1 (by norm_num)).2.2 (by norm_num)

-- A positive integral gain does not rescue a nonpositive coefficient of `s`.
example : ¬ (negativeFeedbackCharacteristic
    (C (1 : ℝ)) (X + C 2) (C (-3) * X + C 1) X).IsHurwitz := by
  rw [(firstOrder_pi_characteristic 2 1 (-3) 1 (by norm_num)).2]
  norm_num

example : ¬ (negativeFeedbackCharacteristic (C (1 : ℝ)) (X * (X + C 4)) (C 0) 1).IsHurwitz := by
  rw [(integrating_proportional_characteristic 4 1 0 (by norm_num) (by norm_num)).2]
  norm_num

-- Below the critical gain both quadratic-formula roots are distinct and real.
example :
    let d : ℝ := 4 ^ 2 - 4 * 1 * 3
    let u := (-(4 : ℂ) + Complex.sqrt (d : ℂ)) / 2
    let v := (-(4 : ℂ) - Complex.sqrt (d : ℂ)) / 2
    u ≠ v ∧ u.im = 0 ∧ v.im = 0 := by
  exact (integrating_proportional_root_locus 4 1 3 (by norm_num)).2.1 (by norm_num)

-- The threshold `a² / (4 * b)` is 4 here. At it, the root -2 has multiplicity two.
example : feedbackQuadratic 4 (1 * 4) = (X - C (-(4 : ℝ) / 2)) ^ 2 := by
  exact ((integrating_proportional_root_locus 4 1 4 (by norm_num)).2.2.1 (by norm_num)).2.2

-- Off the threshold the formula and the qualitative behavior are both preserved.
example :
    let d : ℝ := 4 ^ 2 - 4 * 1 * 5
    let u := (-(4 : ℂ) + Complex.sqrt (d : ℂ)) / 2
    let v := (-(4 : ℂ) - Complex.sqrt (d : ℂ)) / 2
    (∀ z : ℂ, aeval z (feedbackQuadratic 4 (1 * 5)) = 0 ↔ z = u ∨ z = v) ∧
      u.re = -2 ∧ v.re = -2 ∧ 0 < u.im ∧ v.im = -u.im := by
  have h := integrating_proportional_root_locus 4 1 5 (by norm_num)
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  convert h.2.2.2 (by norm_num) using 1 <;> norm_num

-- A negative proportional gain can still stabilize a plant when `a + b * kp` is positive.
example : (negativeFeedbackCharacteristic
    (C (1 : ℝ)) (X + C 3) (C (-1) * X + C 1) X).IsHurwitz := by
  exact (firstOrder_pi_characteristic 3 1 (-1) 1 (by norm_num)).2.2 (by norm_num)

-- A zero integral gain gives a root at zero in the cleared polynomial.
example : ¬ (negativeFeedbackCharacteristic
    (C (1 : ℝ)) (X + C 3) (C 1 * X + C 0) X).IsHurwitz := by
  rw [(firstOrder_pi_characteristic 3 1 1 0 (by norm_num)).2]
  norm_num

-- The imaginary-axis roots of a monic quadratic are not strictly Hurwitz.
example : ¬ ((X ^ 2 + 1) : Polynomial ℝ).IsHurwitz := by
  intro h
  have hz := h Complex.I (by simp [Complex.I_sq])
  simp at hz

example : ¬ (X : Polynomial ℝ).IsHurwitz := by
  intro h
  have hz := h 0 (by simp)
  simp at hz

end ControlTheory
