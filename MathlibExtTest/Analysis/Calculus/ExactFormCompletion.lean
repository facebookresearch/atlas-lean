/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ExactFormCompletion

open ExactFormCompletion Real
open scoped ContDiff

local notation "P" => (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(Prod.fst p), exp (t * Prod.snd p))
local notation "Q" => (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(Prod.fst p), t * exp (t * Prod.snd p))

-- Lebl II, Exercise 9.3.2: an actual globally C¹ potential for the explicit coefficient.
example : ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ x y u v : ℝ,
    fderiv ℝ F (x, y) (u, v) = exp (x * y) * u +
      (if y = 0 then x ^ 2 / 2 else ((x * y - 1) * exp (x * y) + 1) / y ^ 2) * v := by
  refine ⟨P, normalized_potential.1.of_le (by simp), fun x y u v => ?_⟩
  simpa only [vertical_formula x y] using normalized_potential.2.2 (x, y) (u, v)

-- Both branches of the coefficient, including a negatively oriented interval at y = 0.
example : Q (-2, 0) = 2 ∧ Q (1, 1) = 1 := by
  constructor
  · rw [vertical_formula]; norm_num
  · rw [vertical_formula]; norm_num

-- Adding the derivative of y²/2 gives a genuinely y-dependent family member.
example : ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ p v : ℝ × ℝ,
    fderiv ℝ F p v = exp (p.1 * p.2) * v.1 + (Q p + p.2) * v.2 := by
  apply (exact_iff (fun p => Q p + p.2)).mpr
  refine ⟨fun y => y ^ 2 / 2, by fun_prop, fun p => ?_⟩
  have h := (((hasDerivAt_id p.2).fun_pow 2).div_const 2).deriv
  simp only [id_eq] at h
  rw [h]; ring

-- An extra x term cannot arise from any potential with the same horizontal coefficient.
example : ¬ ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ p v : ℝ × ℝ,
    fderiv ℝ F p v = exp (p.1 * p.2) * v.1 + (Q p + p.1) * v.2 := by
  intro H
  obtain ⟨h, -, he⟩ := (exact_iff (fun p => Q p + p.1)).mp H
  have h₀ : (0 : ℝ) = deriv h 0 := add_left_cancel (he (0, 0))
  have h₁ : (1 : ℝ) = deriv h 0 := add_left_cancel (he (1, 0))
  linarith
