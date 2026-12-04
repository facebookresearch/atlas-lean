/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.PellNumberRecurrence

set_option autoImplicit false

/-!
# Pell–Fibonacci–tribonacci triple convolution

For each natural number `n`, twice the sum over triples of nonnegative integers with sum `n`
of their Pell, Fibonacci and tribonacci factors has a closed form in shifted terms of those
sequences. The proof clears the three generating-function denominators and compares coefficients.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29,
  Corollary 23, equation (27) (p. 15).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=15>.
  The denominator for the Pell series uses the recurrence in Theorem 21 (p. 14).
* The Lean proof clears denominators as in `fibStepGF_four` in
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven` and derives the Pell
  denominator by the same coefficient argument as `jacobsthalSeries_denom` in
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumJacobsthalMulTrib`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private noncomputable def pellGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (MetaMathlibExt.pellNumber n : ℚ)

private lemma pellGF_denom : (1 - 2 * X - X ^ 2) * pellGF = X := by
  have h : (1 - 2 * X - X ^ 2) * pellGF = pellGF - 2 * (X * pellGF) - X ^ 2 * pellGF := by
    ring
  rw [h]
  ext n
  rcases n with _ | _ | n
  · simp [pellGF, MetaMathlibExt.pellNumber_initial]
  · norm_num [pellGF, MetaMathlibExt.pellNumber_initial, coeff_succ_X_mul, coeff_X_pow_mul']
  · simp [map_sub, coeff_succ_X_mul, coeff_X_pow_mul', pellGF,
      show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega,
      MetaMathlibExt.pellNumber_succ_succ, coeff_X]

-- Shifting by three leaves only the degree-one correction in the closed form.
private lemma pellGF_mul_fibStepGF_two_three :
    2 * (X ^ 3 * (pellGF * (fibStepGF 2 * fibStepGF 3))) =
      X ^ 2 * pellGF - fibStepGF 3 - X * fibStepGF 3 + 2 * (X * fibStepGF 2) + X := by
  let Dp : PowerSeries ℚ := 1 - 2 * X - X ^ 2
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hp : Dp * pellGF = X := pellGF_denom
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hp₀ : Dp ≠ 0 := left_ne_zero_of_mul (hp.trans_ne (X_ne_zero (R := ℚ)))
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp₀ (one_sub_sum_X_pow_ne_zero 2))
    (one_sub_sum_X_pow_ne_zero 3))
  calc
    _ = 2 * X ^ 3 * ((Dp * pellGF) * (D 2 * fibStepGF 2) * (D 3 * fibStepGF 3)) := by ring
    _ = X ^ 2 * D 2 * D 3 * (Dp * pellGF) - (1 + X) * Dp * D 2 * (D 3 * fibStepGF 3) +
        2 * X * Dp * D 3 * (D 2 * fibStepGF 2) + X * Dp * D 2 * D 3 := by
      simp only [hp, hD]
      norm_num [Dp, D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Closed form for the Pell–Fibonacci–tribonacci triple convolution.** Write $\mathcal{P}_n$
for the Pell numbers, $F_n$ for the Fibonacci numbers and $T_n$ for the tribonacci numbers (the
Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 2$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum \mathcal{P}_{k_1} F_{k_2} T_{k_3} = \mathcal{P}_{n+1} - T_{n+3} - T_{n+2} + 2F_{n+2}$,
where the sum runs over all triples $(k_1, k_2, k_3)$ of nonnegative integers with
$k_1 + k_2 + k_3 = n$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 23. -/
theorem two_mul_compProdSum_pell_fib_trib (n : ℕ) :
    2 * compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep 2, fibStep 3] i k) n =
      (MetaMathlibExt.pellNumber (n + 1) : ℤ) - fibStep 3 (n + 3) -
        fibStep 3 (n + 2) + 2 * fibStep 2 (n + 2) := by
  have h := congrArg (coeff (n + 3) (R := ℚ)) pellGF_mul_fibStepGF_two_three
  have hc (m t : ℕ) : coeff t (fibStepGF m) = (fibStep m t : ℚ) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF m 0 t
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul', le_add_self, ↓reduceIte,
    Nat.add_sub_cancel, show n + 3 - 2 = n + 1 by omega, coeff_succ_X_mul, hc, pellGF,
    coeff_mk, coeff_X, show n + 3 ≠ 1 by omega, add_zero] at h
  have hs : (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ), fibStep 2, fibStep 3] i k) =
      Fin.cons (α := fun _ => ℕ → ℤ) (fun t => (MetaMathlibExt.pellNumber t : ℤ))
        (fun (i : Fin 2) k => fibStep (![2, 3] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs, compProdSum_cons]
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [cast_compProdSum_fibStep, Fin.prod_univ_two, show ![2, 3] (0 : Fin 2) = 2 from rfl,
    show ![2, 3] (1 : Fin 2) = 3 from rfl]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_mk] using h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
