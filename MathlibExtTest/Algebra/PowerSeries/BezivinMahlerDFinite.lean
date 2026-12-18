/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PowerSeries.BezivinMahlerDFinite
import Mathlib.Tactic

/-!
# Tests for Bézivin's rationality theorem

For the nonzero series `F = X ^ 2`, both equations have zero initial coefficient:
`X ^ 4 * F(X ^ 2) - F(X ^ 4) = 0` and `F' - X * F'' = 0`.
-/

open PowerSeries

local notation "𝒳" => (PowerSeries.X : PowerSeries ℂ)

example : ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ 𝒳 ^ 2 * Q.toPowerSeries = P.toPowerSeries := by
  let F := 𝒳 ^ 2
  have hs (n : ℕ) (hn : n ≠ 0) : subst (𝒳 ^ n) F = (𝒳 ^ n) ^ 2 := by
    have h : HasSubst (𝒳 ^ n) := HasSubst.of_constantCoeff_zero' (by simp [hn])
    dsimp only [F]
    rw [subst_pow h, subst_X h]
  have hM : 𝒳 ^ 4 * subst (𝒳 ^ 2) F - subst (𝒳 ^ 4) F = 0 := by
    rw [hs 2 (by decide), hs 4 (by decide)]
    ring
  have hD : derivative F - 𝒳 * derivative (derivative F) = 0 := by
    dsimp only [F]
    rw [derivative_X_sq, derivative_C_mul_X]
    ring
  apply MetaMathlibExt.bezivin_mahler_dfinite_rational 2 (by decide) F
  · refine ⟨2, ![0, Polynomial.X ^ 4, -1], ⟨2, ?_⟩, ?_⟩
    · change (-1 : Polynomial ℂ) ≠ 0
      simp
    · rw [Fin.sum_univ_three]
      change (0 : Polynomial ℂ).toPowerSeries * _ +
        (Polynomial.X ^ 4 : Polynomial ℂ).toPowerSeries * subst (𝒳 ^ 2) F +
        (-1 : Polynomial ℂ).toPowerSeries * subst (𝒳 ^ 4) F = 0
      rw [Polynomial.coe_zero, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_neg,
        Polynomial.coe_one]
      linear_combination hM
  · refine ⟨2, ![0, 1, -Polynomial.X], ⟨1, ?_⟩, ?_⟩
    · change (1 : Polynomial ℂ) ≠ 0
      exact one_ne_zero
    · rw [Fin.sum_univ_three]
      change (0 : Polynomial ℂ).toPowerSeries * F +
        (1 : Polynomial ℂ).toPowerSeries * derivative F +
        (-Polynomial.X : Polynomial ℂ).toPowerSeries * derivative (derivative F) = 0
      rw [Polynomial.coe_zero, Polynomial.coe_one, Polynomial.coe_neg, Polynomial.coe_X]
      linear_combination hD
