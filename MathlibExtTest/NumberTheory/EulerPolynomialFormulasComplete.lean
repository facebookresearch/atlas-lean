/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerPolynomialFormulasComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Polynomial
open MathlibExt.NumberTheory.EulerPolynomialFormulasWanted

namespace MathlibExtTest.NumberTheory.EulerPolynomialFormulasComplete

/-- Positive nonzero test for `eulerPoly_half_appell` at `n = 2`, evaluated at `x = 2`,
where `2^2 * E_2(3/2) = 4 * (9/4 - 3/2) = 3 ≠ 0`. -/
example :
    let S : PowerSeries ℚ := (2 * PowerSeries.exp ℚ) * (1 + PowerSeries.exp ℚ ^ 2)⁻¹
    let Δ : PowerSeries ℚ := PowerSeries.exp ℚ - 1
    (powerSeriesOp S (X ^ 2)).eval 2 = 3 ∧
      S * (2 + 2 * Δ + Δ ^ 2) = 2 + 2 * Δ ∧
      S = (PowerSeries.mk eulerAlpha).subst Δ := by
  intro S Δ
  have h := eulerPoly_half_appell
  refine ⟨?_, h.2.1, h.2.2⟩
  have h2 := congrArg (eval (2 : ℚ)) (h.1 2)
  rw [← h2]
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [eval_smul, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one, smul_eq_mul,
    eulerPoly, eval_sub, Polynomial.bernoulli_def, eval_finsetSum]
  norm_num [Finset.sum_range_succ, _root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two,
    hb3]

/-- Positive nonzero test for `powerSeriesOp_mul_X_sub` on `S = 1 + X + X^2` and `p = X^2`,
evaluating to `5 ≠ 0` at `x = 1`. -/
example :
    let S : PowerSeries ℚ := 1 + PowerSeries.X + PowerSeries.X ^ 2
    (powerSeriesOp S (X * X ^ 2) - X * powerSeriesOp S (X ^ 2)).eval 1 = 5 := by
  intro S
  rw [powerSeriesOp_mul_X_sub]
  have hS' : PowerSeries.derivative S = 1 + 2 * PowerSeries.X := by
    simp only [S, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
      PowerSeries.derivative_pow, Nat.cast_ofNat, mul_one, zero_add]
    ring
  rw [hS']
  simp only [powerSeriesOp, natDegree_X_pow, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, eval_add, eval_smul, smul_eq_mul]
  have hc0 : PowerSeries.coeff 0 (1 + 2 * PowerSeries.X : PowerSeries ℚ) = 1 := by
    simp
  have hc1 : PowerSeries.coeff 1 (1 + 2 * PowerSeries.X : PowerSeries ℚ) = 2 := by
    simp [PowerSeries.coeff_X]
  have hc2 : PowerSeries.coeff 2 (1 + 2 * PowerSeries.X : PowerSeries ℚ) = 0 := by
    simp [PowerSeries.coeff_X]
  rw [hc0, hc1, hc2]
  norm_num [derivative_X_pow]

/-- Positive nonzero test for `eulerPolyGen_eq_sum` at `α = 1`, `n = 2`, `m = 1`,
where both sides evaluate to `2 ≠ 0` at `x = 2`. -/
example :
    (eulerPolyGen (1 : ℂ) 2).eval 2 = 2 ∧
      eulerPolyGen (1 : ℂ) 2 =
        ∑ k ∈ Finset.range 2,
          C ((-1) ^ k / (2 : ℂ) ^ (2 + k) *
              ((ascPochhammer ℂ k).eval 1 / (Nat.factorial k : ℂ))) *
            ∑ j ∈ Finset.range (2 * k + 1),
              C ((-1) ^ j * (Nat.choose (2 * k) j : ℂ)) *
                (C 2 * X + C ((j : ℂ) - 1 - k)) ^ 2 := by
  have heq := eulerPolyGen_eq_sum (1 : ℂ) 2 1 (by omega)
  refine ⟨?_, heq⟩
  rw [heq]
  norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval, eval_mul, eval_add, eval_pow,
    eval_C, eval_X]

/-- Negative boundary test: dropping `hm : n / 2 ≤ m` in `eulerPolyGen_eq_sum` fails at
`α = 1`, `n = 2`, `m = 0` (`¬ (2 / 2 ≤ 0)`): LHS evaluates to `0` at `x = 0`, while the
`m = 0` truncated RHS evaluates to `1 / 4 ≠ 0`. -/
example :
    eulerPolyGen (1 : ℂ) 2 ≠
      ∑ k ∈ Finset.range 1,
        C ((-1) ^ k / (2 : ℂ) ^ (2 + k) *
            ((ascPochhammer ℂ k).eval 1 / (Nat.factorial k : ℂ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            C ((-1) ^ j * (Nat.choose (2 * k) j : ℂ)) *
              (C 2 * X + C ((j : ℂ) - 1 - k)) ^ 2 := by
  intro h
  have h0 := congrArg (eval (0 : ℂ)) h
  have hlhs : (eulerPolyGen (1 : ℂ) 2).eval 0 = 0 := by
    rw [eulerPolyGen_eq_sum (1 : ℂ) 2 1 (by omega)]
    norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval, eval_mul, eval_add, eval_pow,
      eval_C, eval_X]
  rw [hlhs] at h0
  norm_num [Finset.sum_range_succ, eval_mul, eval_add, eval_pow, eval_C, eval_X] at h0

end MathlibExtTest.NumberTheory.EulerPolynomialFormulasComplete
