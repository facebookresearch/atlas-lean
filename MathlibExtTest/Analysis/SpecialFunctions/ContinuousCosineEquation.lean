/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.ContinuousCosineEquation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Real

-- Jiří Lebl, Basic Analysis II, v6.3, §11.4, Exercise 11.4.7, p. 168: both complex addition laws.
example (z w : ℂ) : Complex.sin (z + w) = Complex.sin z * Complex.cos w +
    Complex.cos z * Complex.sin w ∧ Complex.cos (z + w) = Complex.cos z * Complex.cos w -
      Complex.sin z * Complex.sin w := ⟨Complex.sin_add .., Complex.cos_add ..⟩

-- A single value above one fixes the hyperbolic branch and its nonnegative frequency uniquely.
example {c : ℝ → ℝ} (hc : ContinuousAt c 0) (h : ∀ x y, c (x+y) + c (x-y) = 2 * c x * c y)
    (h₁ : c 1 = cosh 1) : c = cosh := by
  have hgt : 1 < cosh 1 := by simp
  rcases (continuous_cosine_equation_iff hc).mp h with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · simp at h₁; linarith
  · simp at h₁; linarith [cos_le_one r]
  · simp at h₁
    have he : r = 1 := by
      rcases lt_trichotomy r 1 with hlt | he | hgt'
      · have hh := cosh_lt_cosh.mpr (by simpa [abs_of_nonneg hr] using hlt : |r| < |(1 : ℝ)|)
        linarith
      · exact he
      · have hh := cosh_lt_cosh.mpr (by simpa [abs_of_nonneg hr] using hgt' : |(1 : ℝ)| < |r|)
        linarith
    simp [he]

-- A negative value instead forces a cosine and hence a uniform bound on the whole line.
example {c : ℝ → ℝ} (hc : ContinuousAt c 0) (h : ∀ x y, c (x+y) + c (x-y) = 2 * c x * c y)
    {t : ℝ} (ht : c t < 0) : ∀ x, |c x| ≤ 1 := by
  rcases (continuous_cosine_equation_iff hc).mp h with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · simp at ht
  · intro x; exact abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩
  · exact ((cosh_pos _).not_gt ht).elim

-- The reverse direction gives the equation for a nonunit-frequency hyperbolic cosine.
example (x y : ℝ) : cosh (3 * (x+y)) + cosh (3 * (x-y)) = 2 * cosh (3*x) * cosh (3*y) := by
  exact ((continuous_cosine_equation_iff (c := fun t : ℝ => cosh (3*t)) (by fun_prop)).mpr
    (Or.inr (Or.inr ⟨3, by norm_num, rfl⟩))) x y

-- The normalization c(0)=1 must not be assumed until the zero solution is separated.
example : ∀ x y : ℝ, (0 : ℝ → ℝ) (x+y) + (0 : ℝ → ℝ) (x-y) = 2 * (0 : ℝ → ℝ) x * (0 : ℝ → ℝ) y :=
  (continuous_cosine_equation_iff (c := 0) continuousAt_const).mpr (Or.inl rfl)
