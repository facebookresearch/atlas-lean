/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triple convolution of Fibonacci step sequences of orders 3, 4 and 5

For natural numbers `n ≥ 7`, twice the sum over triples of nonnegative integers with
sum `n - 7` of the products of the three Fibonacci step numbers is a linear combination
of their shifted terms. The proof clears the three generating-function denominators and
compares coefficients.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29,
  Theorem 27 (p. 18). The denominator equations are in §1 (p. 2).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=18>.
* The Lean proof follows the denominator-clearing argument of `fibStepGF_four` and uses
  `cast_compProdSum_fibStep` from
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries

-- Clear the three denominators and check the resulting polynomial identity.
private lemma fibStepGF_trib_tetra_penta :
    2 * (X ^ 7 * (fibStepGF 3 * fibStepGF 4 * fibStepGF 5)) =
      fibStepGF 5 + X ^ 2 * fibStepGF 5 + X ^ 4 * fibStepGF 5 +
        fibStepGF 3 - X ^ 2 * fibStepGF 3 - 2 * fibStepGF 4 := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := by
    intro hm
    exact (X_ne_zero (R := ℚ)) (by simpa [hm] using (hD m).symm)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hD₀ 3) (hD₀ 4)) (hD₀ 5))
  calc
    _ = 2 * X ^ 7 * (D 3 * fibStepGF 3) * (D 4 * fibStepGF 4) * (D 5 * fibStepGF 5) := by ring
    _ = (1 + X ^ 2 + X ^ 4) * D 3 * D 4 * (D 5 * fibStepGF 5) +
        (1 - X ^ 2) * D 4 * D 5 * (D 3 * fibStepGF 3) -
        2 * D 3 * D 5 * (D 4 * fibStepGF 4) := by
      simp only [hD]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Triple convolution of the tribonacci, tetranacci and pentanacci numbers.** Write $T_n$,
$Q_n$ and $P_n$ for the Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 3, 4, 5$ respectively.
For every integer $n \ge 7$,
$2 \sum T_{k_1} Q_{k_2} P_{k_3} = P_n + P_{n-2} + P_{n-4} + T_n - T_{n-2} - 2Q_n$, where the sum
runs over all triples $(k_1, k_2, k_3)$ of nonnegative integers with $k_1 + k_2 + k_3 = n - 7$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 27. -/
theorem two_mul_compProdSum_trib_tetra_penta (n : ℕ)
    (hn : 7 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 3, fibStep 4, fibStep 5] i k) (n - 7) =
      fibStep 5 n + fibStep 5 (n - 2) + fibStep 5 (n - 4) +
        fibStep 3 n - fibStep 3 (n - 2) - 2 * fibStep 4 n := by
  have h := congrArg (coeff n (R := ℚ)) fibStepGF_trib_tetra_penta
  have h₀ (m : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 n
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul_fibStepGF, h₀] at h
  rw [coeff_X_pow_mul', ite_eq_left hn] at h
  have hs : (fun i k => ![fibStep 3, fibStep 4, fibStep 5] i k) =
      (fun (i : Fin 3) k => fibStep (![3, 4, 5] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  exact h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumTribTetraPenta
