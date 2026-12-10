/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.FractionalRouthHurwitz
import Mathlib.Algebra.CubicDiscriminant

/-!
# Tests for fractional Routh–Hurwitz conditions in low dimension

Concrete instances exercising each case of
`fractional_routh_hurwitz_low_dim`.
-/

namespace DomainsTest.Biology.FractionalRouthHurwitz

open WantedExt.Biology.FractionalRouthHurwitzWanted

/-- Linear case, stable: the root `-2` has argument `π`. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X + Polynomial.C 2) := by
  obtain ⟨h1, -, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  exact (h1 2 (1 / 2) (by norm_num) (by norm_num)).2 (by norm_num)

/-- Linear case, unstable: the root `2` has argument `0`. -/
example : ¬ IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X + Polynomial.C (-2)) := by
  obtain ⟨h1, -, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  intro hs
  have hneg := (h1 (-2) (1 / 2) (by norm_num) (by norm_num)).1 hs
  norm_num at hneg

/-- Quadratic Routh–Hurwitz case: both roots in the left half-plane. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2) := by
  obtain ⟨-, h2, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  exact (h2 3 2 (1 / 2) (by norm_num) (by norm_num)).2
    (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Quadratic case with purely imaginary roots `±i`. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1) := by
  obtain ⟨-, h2, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  exact (h2 0 1 (1 / 2) (by norm_num) (by norm_num)).2
    (Or.inr (Or.inl ⟨rfl, by norm_num⟩))

/-- Quadratic unstable-focus case: `|arctan| = π / 3 > π / 4`. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C 1) := by
  obtain ⟨-, h2, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  apply (h2 (-1) 1 (1 / 2) (by norm_num) (by norm_num)).2
  refine Or.inr (Or.inr ⟨by norm_num, by norm_num, ?_⟩)
  have hsqrt : (4 : ℝ) * 1 - (-1) ^ 2 = 3 := by norm_num
  rw [hsqrt]
  have hdiv : Real.sqrt 3 / (-1 : ℝ) = -Real.sqrt 3 := by rw [div_neg, div_one]
  rw [hdiv, Real.arctan_neg, Real.arctan_sqrt_three, abs_neg,
    abs_of_pos (by linarith [Real.pi_pos])]
  have hpi := Real.pi_pos
  linarith

/-- Quadratic unstable case: `a₂ < 0` forces a positive real root. -/
example : ¬ IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C (-1)) := by
  obtain ⟨-, h2, -, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  intro hs
  have hdisj := (h2 1 (-1) (1 / 2) (by norm_num) (by norm_num)).1 hs
  rcases hdisj with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ <;> norm_num at h

/-- Cubic case with positive discriminant `4`: Routh–Hurwitz applies. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X +
      Polynomial.C 6) := by
  obtain ⟨-, -, h3, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  have hdisc : 0 < (⟨1, 6, 11, 6⟩ : Cubic ℝ).discr := by
    simp only [Cubic.discr]
    norm_num
  exact (h3 6 11 6 (1 / 2) (by norm_num) (by norm_num) hdisc).2
    ⟨by norm_num, by norm_num, by norm_num⟩

/-- Cubic case with positive discriminant `4`: Routh–Hurwitz fails, unstable. -/
example : ¬ IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 3 + Polynomial.C (-6) * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X +
      Polynomial.C (-6)) := by
  obtain ⟨-, -, h3, -, -, -⟩ := fractional_routh_hurwitz_low_dim
  intro hs
  have hdisc : 0 < (⟨1, -6, 11, -6⟩ : Cubic ℝ).discr := by
    simp only [Cubic.discr]
    norm_num
  have hRH := (h3 (-6) 11 (-6) (1 / 2) (by norm_num) (by norm_num) hdisc).1 hs
  rcases hRH with ⟨h1, -, -⟩
  norm_num at h1

/-- Cubic case with discriminant `-16`: nonnegative coefficients suffice. -/
example : IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
      Polynomial.C 1) := by
  obtain ⟨-, -, -, h4, -, -⟩ := fractional_routh_hurwitz_low_dim
  have hdisc : (⟨1, 1, 1, 1⟩ : Cubic ℝ).discr < 0 := by
    simp only [Cubic.discr]
    norm_num
  exact h4 1 1 1 (1 / 2) (by norm_num) (by norm_num) hdisc (by norm_num) (by norm_num)
    (by norm_num)

/-- Cubic case with discriminant `-27`: right half-plane roots need `α < 2/3`. -/
example : IsFractionallyStable (3 / 5 : ℝ)
    (Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C 1) := by
  obtain ⟨-, -, -, h4, -, -⟩ := fractional_routh_hurwitz_low_dim
  have hdisc : (⟨1, 0, 0, 1⟩ : Cubic ℝ).discr < 0 := by
    simp only [Cubic.discr]
    norm_num
  exact h4 0 0 1 (3 / 5) (by norm_num) (by norm_num) hdisc (by norm_num) (by norm_num)
    (by norm_num)

/-- Cubic case with `a₁ * a₂ = a₃`: roots `-2` and `±√3 i`. -/
example : IsFractionallyStable (3 / 4 : ℝ)
    (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
      Polynomial.C 6) := by
  obtain ⟨-, -, -, -, h5, -⟩ := fractional_routh_hurwitz_low_dim
  have hdisc : (⟨1, 2, 3, 6⟩ : Cubic ℝ).discr < 0 := by
    simp only [Cubic.discr]
    norm_num
  exact h5 2 3 6 hdisc (by norm_num) (by norm_num) (by norm_num) (3 / 4) (by norm_num)
    (by norm_num)

/-- A monic quartic with nonpositive constant term is not fractionally stable. -/
example : ¬ IsFractionallyStable (1 / 2 : ℝ)
    (Polynomial.X ^ 4 + Polynomial.C 1 * Polynomial.X - Polynomial.C 1) := by
  obtain ⟨-, -, -, -, -, h6⟩ := fractional_routh_hurwitz_low_dim
  intro hs
  have hmonic : Polynomial.Monic
      (Polynomial.X ^ 4 + Polynomial.C (1 : ℝ) * Polynomial.X - Polynomial.C 1) := by
    rw [add_sub_assoc]
    apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
    rw [max_lt_iff]
    refine ⟨?_, ?_⟩
    · have h : (Polynomial.C (1 : ℝ) * Polynomial.X).degree ≤ 1 := by
        have e : Polynomial.C (1 : ℝ) * Polynomial.X = Polynomial.X := by simp
        rw [e]
        exact le_of_eq Polynomial.degree_X
      exact lt_of_le_of_lt h (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hpos := h6 _ (1 / 2) (by norm_num) (by norm_num) hmonic hs
  have hcoeff : (Polynomial.X ^ 4 + Polynomial.C (1 : ℝ) * Polynomial.X - Polynomial.C 1).coeff 0
      = -1 := by
    simp [Polynomial.coeff_X_pow]
  rw [hcoeff] at hpos
  norm_num at hpos

end DomainsTest.Biology.FractionalRouthHurwitz
