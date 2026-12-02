/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Convolution of the Jacobsthal and tribonacci numbers

The generating function `J` of the Jacobsthal numbers satisfies `(1 - X - 2X²) J = X`, and the
generating function `T` of the tribonacci numbers satisfies `(1 - X - X² - X³) T = X`. Clearing
both denominators shows `2 X³ J T = (2X² + X) J - (1 + X²) T + X`, and the claim is the coefficient
of `X^{n+3}`.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 20,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

/-- **Jacobsthal numbers.** The Jacobsthal numbers are the integers $J_n$ defined by $J_0 = 0$,
$J_1 = 1$ and $J_{n+2} = J_{n+1} + 2 J_n$ for all $n \ge 0$. -/
def jacobsthalSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n

/-- The generating function of the Jacobsthal numbers. -/
private noncomputable def jacGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (jacobsthalSeq n : ℚ)

/-- **Clearing the Jacobsthal generating-function denominator.** Multiplying the series
$\sum_{n\ge0} J_n X^n$ by $1-X-2X^2$ gives $X$. -/
lemma jacobsthalSeries_denom :
    (1 - X - 2 * X ^ 2) * (PowerSeries.mk fun n => (jacobsthalSeq n : ℚ)) = X := by
  change (1 - X - 2 * X ^ 2) * jacGF = X
  have e : (1 - X - 2 * X ^ 2) * jacGF =
      jacGF - X * jacGF - X * (X * jacGF) - X * (X * jacGF) := by
    ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp [jacGF, jacobsthalSeq]
  · simp [jacGF, jacobsthalSeq, coeff_succ_X_mul]
  · simp only [map_sub, coeff_succ_X_mul, jacGF, coeff_mk, coeff_X]
    simp [jacobsthalSeq]
    ring

private lemma tribGF_denom : (1 - X - X ^ 2 - X ^ 3) * fibStepGF 3 = X := by
  have h := one_sub_sum_X_pow_mul_fibStepGF 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    pow_one] at h
  linear_combination h

private lemma jac_mul_trib :
    X ^ 3 * (jacGF * fibStepGF 3) + X ^ 3 * (jacGF * fibStepGF 3) =
      X * (X * jacGF) + X * (X * jacGF) + X * jacGF - fibStepGF 3 - X * (X * fibStepGF 3) +
        X := by
  have h1 : (1 - X - 2 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simp at this
  have h2 : (1 - X - X ^ 2 - X ^ 3 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simp at this
  have hJ : (1 - X - 2 * X ^ 2) * jacGF = X := jacobsthalSeries_denom
  apply mul_left_cancel₀ (mul_ne_zero h1 h2)
  linear_combination
    (2 * X ^ 3 * ((1 - X - X ^ 2 - X ^ 3) * fibStepGF 3) -
        (1 - X - X ^ 2 - X ^ 3) * (2 * X ^ 2 + X)) * hJ +
      (2 * X ^ 4 + (1 - X - 2 * X ^ 2) * (1 + X ^ 2)) * tribGF_denom

/-- **Convolution of the Jacobsthal and tribonacci numbers.** Write $J_n$ for the Jacobsthal
numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2J_n$) and $T_n$ for the tribonacci numbers
(the Fibonacci $3$-step numbers $F^{(3)}_n$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} J_j T_{n-j} = 2J_{n+1} + J_{n+2} - T_{n+3} - T_{n+1}$.

The source prints this identity with a factor $1/2$ on part of the right-hand side; it is stated
here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 20. -/
public theorem two_mul_sum_jacobsthal_mul_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        jacobsthalSeq j * fibStep 3 (n - j) =
      2 * jacobsthalSeq (n + 1) + jacobsthalSeq (n + 2) -
        fibStep 3 (n + 3) - fibStep 3 (n + 1) := by
  have hc := congrArg (coeff (n + 3) (R := ℚ)) jac_mul_trib
  have h1 : n + 3 ≠ 1 := by omega
  have e1 : coeff (n + 3) (X ^ 3 * (jacGF * fibStepGF 3)) = coeff n (jacGF * fibStepGF 3) := by
    rw [coeff_X_pow_mul']
    simp
  have key : ∀ t, coeff t (jacGF * fibStepGF 3) =
      ∑ j ∈ Finset.range (t + 1), (jacobsthalSeq j : ℚ) * (fibStep 3 (t - j) : ℚ) := fun t => by
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, jacGF, fibStepGF,
      coeff_mk]
  have cJ : ∀ t, coeff t jacGF = (jacobsthalSeq t : ℚ) := fun t => coeff_mk ..
  have cT : ∀ t, coeff t (fibStepGF 3) = (fibStep 3 t : ℚ) := fun t => coeff_mk ..
  simp only [map_sub, map_add, e1, key, coeff_succ_X_mul, coeff_X, h1, cJ, cT, ↓reduceIte,
    add_zero] at hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  linear_combination hc

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
