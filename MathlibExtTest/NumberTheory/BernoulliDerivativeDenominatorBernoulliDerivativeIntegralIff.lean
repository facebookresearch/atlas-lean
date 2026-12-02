/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for `BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff` -/

namespace MathlibExtTest.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff

open MetaMathlibExt
open Polynomial

private theorem coprimePart_values :
    bernoulliDiffDenominatorCoprimePart 1 = 1 ∧
    bernoulliDiffDenominatorCoprimePart 2 = 1 ∧
    bernoulliDiffDenominatorCoprimePart 3 = 2 := by
  have h := bernoulliDiffDenominatorCoprimePart_small
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example : bernoulliDiffDenominatorCoprimePart 1 = 1 :=
  (bernoulli_derivative_integral_iff 1 le_rfl).1.mp
    one_mem_bernoulliIntegralDerivativeIndices_one

example : (1 + 1 : ℕ).Prime :=
  (bernoulli_derivative_integral_iff 1 le_rfl).2.2
    one_mem_bernoulliIntegralDerivativeIndices_one

-- `n = 2`: `𝔻^⊥₂ = 1`, so `B₂'(x) = 2x - 1` is integral and the denominator of `B₁(x)` is
-- `rad 2 = 2`.
example : 2 ∈ bernoulliIntegralDerivativeIndices 1 :=
  (bernoulli_derivative_integral_iff 2 (by decide)).1.mpr coprimePart_values.2.1

example : polynomialDenominator (Polynomial.bernoulli 1) =
    UniqueFactorizationMonoid.radical 2 :=
  (bernoulli_derivative_integral_iff 2 (by decide)).2.1.mp coprimePart_values.2.1

-- `n = 3`: `𝔻^⊥₃ = 2`, so `B₃'(x) = 3x² - 3x + 1/2` is not integral and the denominator of
-- `B₂(x)` (which is 6) is not `rad 3 = 3`.
example : 3 ∉ bernoulliIntegralDerivativeIndices 1 := by
  intro h
  have h' := (bernoulli_derivative_integral_iff 3 (by decide)).1.mp h
  rw [coprimePart_values.2.2] at h'
  contradiction

example : polynomialDenominator (Polynomial.bernoulli 2) ≠
    UniqueFactorizationMonoid.radical 3 := by
  intro h
  have h' := (bernoulli_derivative_integral_iff 3 (by decide)).2.1.mpr h
  rw [coprimePart_values.2.2] at h'
  contradiction

-- The coefficients of B₂ from constant to leading term are 1/6, -1, 1.
private theorem denom_bernoulli_two : polynomialDenominator (Polynomial.bernoulli 2) = 6 := by
  have h₂ : _root_.bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  apply Nat.dvd_antisymm
  · rw [polynomialDenominator_dvd_iff]
    intro i
    by_cases hi : i ≤ 2
    · interval_cases i <;>
        norm_num [coeff_bernoulli, h₂, _root_.bernoulli_one, _root_.bernoulli_zero]
    · simp [coeff_bernoulli, hi]
  · have h := coeff_den_dvd_polynomialDenominator (Polynomial.bernoulli 2) 0
    norm_num [coeff_bernoulli, h₂] at h
    exact h

-- B₃′ = 3B₂ has denominator 2; B₄″ = 12B₂ has denominator 1.
example : polynomialDenominator (derivative (Polynomial.bernoulli 3)) = 2 := by
  rw [derivative_bernoulli, polynomialDenominator_natCast_mul _ _ (by decide), denom_bernoulli_two]
  decide

example : polynomialDenominator (derivative^[2] (Polynomial.bernoulli 4)) = 1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_bernoulli,
    ← C_eq_natCast, derivative_C_mul, derivative_bernoulli, C_eq_natCast, ← mul_assoc,
    ← Nat.cast_mul, polynomialDenominator_natCast_mul _ _ (by decide), denom_bernoulli_two]
  decide

-- A second derivative of the linear polynomial B₁ vanishes.
example : polynomialDenominator (derivative^[2] (Polynomial.bernoulli 1)) = 1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.bernoulli_one,
    derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one,
    polynomialDenominator_eq_one_iff]
  simp

example : ¬ 2 ∣ polynomialDenominator (derivative^[2] (Polynomial.bernoulli 4)) :=
  (bernoulli_higher_derivative_denominator 2 4 (by decide) (by decide)).2.2.1 2 Nat.prime_two le_rfl

end MathlibExtTest.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
