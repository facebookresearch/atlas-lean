/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistep
import MathlibExt.Analysis.ODE.RungeKutta
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Regression tests for the public linear multistep interface. -/

namespace MathlibExt.Analysis.Numerical

open LinearMultistepData Polynomial

private noncomputable def oneStep (β : Fin 2 → ℝ) : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] β
    (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem ab2_last_ne : (![0, -1, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem ab2_first_ne : (![(-1 / 2), 3 / 2, 0] : Fin 3 → ℝ) 0 ≠ 0 := by
  norm_num

private noncomputable def ab2 : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![0, -1, 1] ![-1 / 2, 3 / 2, 0]
    ab2_last_ne (Or.inr ab2_first_ne)

example : (oneStep ![1, 0]).IsExplicit := by
  norm_num [oneStep, isExplicit_iff, Fin.last]

example : ¬ (oneStep ![0, 1]).IsExplicit := by
  norm_num [oneStep, isExplicit_iff, Fin.last]

example : ¬ (oneStep ![1 / 2, 1 / 2]).IsExplicit := by
  norm_num [oneStep, isExplicit_iff, Fin.last]

private theorem firstPolynomial (β : Fin 2 → ℝ) : (oneStep β).rho = X - 1 := by
  ext i
  rcases i with _ | _ | i
  all_goals norm_num [oneStep, coeff_rho, coeff_sub, coeff_X, coeff_one]

private theorem secondPolynomial (β : Fin 2 → ℝ) : (oneStep β).sigma = C (β 0) + monomial 1 (β 1) := by
  ext i
  rcases i with _ | _ | i
  all_goals norm_num [oneStep, coeff_sigma, coeff_add, coeff_C, coeff_monomial_apply]

example : (oneStep ![1, 0]).rho = X - 1 ∧ (oneStep ![1, 0]).sigma = 1 := by
  refine ⟨firstPolynomial _, ?_⟩
  simpa using secondPolynomial ![1, 0]

example : (oneStep ![0, 1]).rho = X - 1 ∧ (oneStep ![0, 1]).sigma = X := by
  refine ⟨firstPolynomial _, ?_⟩
  simpa [monomial_one_one_eq_X] using secondPolynomial ![0, 1]

example : (oneStep ![1 / 2, 1 / 2]).rho = X - 1 ∧
    (oneStep ![1 / 2, 1 / 2]).sigma = C (1 / 2) * (1 + X) := by
  refine ⟨firstPolynomial _, ?_⟩
  simpa [mul_add, C_mul_X_eq_monomial] using secondPolynomial ![1 / 2, 1 / 2]

-- The two-step stencil has a nonzero quadratic coefficient in its first polynomial.
example : ab2.rho = X ^ 2 - X := by
  ext i
  rcases i with _ | _ | _ | i
  all_goals norm_num [ab2, coeff_rho, coeff_sub, coeff_X_pow, coeff_X]

example : ab2.sigma = monomial 1 (3 / 2) - C (1 / 2) := by
  ext i
  rcases i with _ | _ | _ | i
  all_goals norm_num [ab2, coeff_sigma, coeff_sub, coeff_monomial_apply, coeff_C]

private noncomputable def field (t y : ℝ) : ℝ := t + y

-- Explicit Euler from (x₀, y₀) = (1, 3) with h = 2:
-- y₁ = 3 + 2(1 + 3) = 11 and y₂ = 11 + 2(3 + 11) = 39.
-- The sample y₃ = 0 does not satisfy the update and is beyond X = 5.
private noncomputable def eulerValues : ℕ → ℝ
  | 0 => 3
  | 1 => 11
  | 2 => 39
  | _ => 0

private theorem eulerTrace : (oneStep ![1, 0]).IsTrace field 1 5 2 ![3] eulerValues := by
  rw [oneStep, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num [eulerValues]
  · intro n hn
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ 2 := by linarith
    have hn'' : n + 1 ≤ 2 := by exact_mod_cast hn'
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;>
      norm_num [Fin.sum_univ_one, Fin.last, field, eulerValues]

-- A client uses the multistep trace to connect to the existing one-stage RK Euler API.
example (n : ℕ) (hn : 1 + ((n + 1 : ℕ) : ℝ) * 2 ≤ 5) :
    eulerValues (n + 1) = ODE.RungeKutta.rkStep ODE.RungeKutta.eulerRK
      field (1 + (n : ℝ) * 2) (eulerValues n) 2 := by
  have ht := eulerTrace
  rw [oneStep] at ht
  have he := explicit_update ht (isExplicit_iff.mpr (by norm_num [Fin.last])) n hn
  rw [ODE.RungeKutta.euler_step, smul_eq_mul]
  simpa [Fin.sum_univ_one, Fin.last, sub_neg_eq_add, add_comm] using he

private theorem nonmonic_last_ne : (![-1, 2] : Fin 2 → ℝ) (Fin.last 1) ≠ 0 := by
  norm_num [Fin.last]

private noncomputable def nonmonicStep : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 2] ![1, 0] nonmonic_last_ne
    (Or.inl (by norm_num))

-- At x₀ = 0, X = 2 and h = 2, only the first window fits. With y₀ = 0 and f = 1,
-- its equation is 2y₁ = 2, so y₁ = 1 works but y₁ = 2 (omitting the division) does not.
example : nonmonicStep.IsTrace (fun _ _ ↦ 1) 0 2 2 ![0] (fun n ↦ if n = 0 then 0 else 1) := by
  rw [nonmonicStep, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · intro n hn
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ 1 := by linarith
    have hn'' : n + 1 ≤ 1 := by exact_mod_cast hn'
    have : n = 0 := by omega
    subst n
    norm_num [Fin.sum_univ_one, Fin.last]

example : ¬ nonmonicStep.IsTrace (fun _ _ ↦ 1) 0 2 2 ![0] (fun n ↦ if n = 0 then 0 else 2) := by
  rw [nonmonicStep, isTrace_iff]
  intro hy
  have hw := hy.2.2.2 0 (by norm_num)
  norm_num [Fin.sum_univ_one, Fin.last] at hw

-- Backward Euler: y₁ - 3 = 2(3 + y₁) gives y₁ = -9.
example : (oneStep ![0, 1]).IsTrace field 1 3 2 ![3] (fun n ↦ if n = 0 then 3 else -9) := by
  rw [oneStep, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · intro n hn
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ 1 := by linarith
    have hn'' : n + 1 ≤ 1 := by exact_mod_cast hn'
    have : n = 0 := by omega
    subst n
    norm_num [Fin.sum_univ_one, Fin.last, field]

-- Trapezium: y₁ - 2 = (3 + (2 + y₁)) / 2 gives y₁ = 9.
example : (oneStep ![1 / 2, 1 / 2]).IsTrace field 1 2 1 ![2] (fun n ↦ if n = 0 then 2 else 9) := by
  rw [oneStep, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · intro n hn
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ 1 := by linarith
    have hn'' : n + 1 ≤ 1 := by exact_mod_cast hn'
    have : n = 0 := by omega
    subst n
    norm_num [Fin.sum_univ_one, Fin.last, field]

private noncomputable def abValues (a : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => 5
  | 2 => a
  | _ => 0

-- Two-step Adams–Bashforth at x₀ = 1, h = 2: f₀ = 3, f₁ = 8, and
-- y₂ = 5 + 2((-1/2) × 3 + (3/2) × 8) = 26. Only the window ending at x₂ = 5 fits.
example : ab2.IsTrace field 1 5 2 ![2, 5] (abValues 26) := by
  rw [ab2, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [abValues]
  · intro n hn
    have hn' : ((n + 2 : ℕ) : ℝ) ≤ 2 := by linarith
    have hn'' : n + 2 ≤ 2 := by exact_mod_cast hn'
    have : n = 0 := by omega
    subst n
    norm_num [Fin.sum_univ_two, Fin.last, field, abValues]

-- The value 0 at index 2 is rejected at the closed endpoint x₂ = 5 ...
example : ¬ ab2.IsTrace field 1 5 2 ![2, 5] (abValues 0) := by
  rw [ab2, isTrace_iff]
  intro hy
  have hb := hy.2.2.2 0 (by norm_num)
  norm_num [Fin.sum_univ_two, Fin.last, field, abValues] at hb

-- ... but is unconstrained when no full window fits.
example : ab2.IsTrace field 1 4 2 ![2, 5] (abValues 0) := by
  rw [ab2, isTrace_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [abValues]
  · intro n hn
    have hl : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    linarith

-- The second starting value is checked even when there is no full window.
example : ¬ ab2.IsTrace field 1 4 2 ![2, 6] (abValues 0) := by
  rw [ab2, isTrace_iff]
  intro hy
  have hb := hy.2.2.1 (1 : Fin 2)
  norm_num [abValues] at hb

example : ¬ ab2.IsTrace field 1 1 0 ![2, 5] (abValues 26) := by
  rw [ab2, isTrace_iff]
  exact fun hy ↦ (lt_irrefl (0 : ℝ)) hy.2.1

example : ¬ ab2.IsTrace field 1 0 2 ![2, 5] (abValues 26) := by
  rw [ab2, isTrace_iff]
  exact fun hy ↦ (not_le_of_gt zero_lt_one) hy.1

end MathlibExt.Analysis.Numerical
