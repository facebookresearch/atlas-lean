/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.NumberTheory.TruncatedLogDiscriminantPrimePower

/-! # Tests for truncated logarithmic discriminants at prime powers -/

open MetaMathlibExt Polynomial

-- The smallest eligible prime and positive exponent.
example : ¬ IsSquare (truncatedLogPolynomial 5).discr :=
  (discr_truncatedLog_prime_power (p := 5) (e := 1) (by decide) (by decide) (by decide)).1
    (by decide)

-- The first even exponent gives both directions of the nonsquare criterion.
example : (¬ IsSquare (truncatedLogPolynomial 25).discr) ↔
    ¬ IsSquare (truncatedLogResultantProduct 25 : ℚ) :=
  (discr_truncatedLog_prime_power (p := 5) (e := 2) (by decide) (by decide) (by decide)).2
    (by decide)

example : ¬ IsSquare (truncatedLogPolynomial 125).discr :=
  (discr_truncatedLog_prime_power (p := 5) (e := 3) (by decide) (by decide) (by decide)).1
    (by decide)

-- The cubic formula applied to F₃ with coefficients 1, 1, 1/2, 1/3 gives −19/12.
example : (truncatedLogPolynomial 3).discr = -(19 / 12) ∧
    ¬ IsSquare (truncatedLogPolynomial 3).discr := by
  have hdeg : (truncatedLogPolynomial 3).natDegree = 3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [coeff_truncatedLogPolynomial, ite_eq_right (by omega), ite_eq_right hj.not_ge]
    · norm_num [coeff_truncatedLogPolynomial]
  rw [discr_of_degree_eq_three ((degree_eq_iff_natDegree_eq_of_pos (by decide)).mpr hdeg)]
  norm_num [coeff_truncatedLogPolynomial]

-- Exercise each of the theorem's four alternatives.
example : ¬ IsSquare (truncatedLogPolynomial 4).discr :=
  not_isSquare_discr_truncatedLog (by decide) (.inl rfl)

example : ¬ IsSquare (truncatedLogPolynomial 2).discr :=
  not_isSquare_discr_truncatedLog (by decide) (.inr (.inl rfl))

example : ¬ IsSquare (truncatedLogPolynomial 3).discr :=
  not_isSquare_discr_truncatedLog (by decide) (.inr (.inr (.inl rfl)))

example : ¬ IsSquare (truncatedLogPolynomial (5 ^ 3)).discr :=
  not_isSquare_discr_truncatedLog (by decide)
    (.inr (.inr (.inr ⟨rfl, 5, 3, by decide, ⟨1, rfl⟩, rfl⟩)))
