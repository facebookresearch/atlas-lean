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
# Triple convolution of Fibonacci step sequences of orders 2, 4 and 5

For natural numbers `n ≥ 5`, twice the sum over triples of nonnegative integers with
sum `n - 5` of the products of the three Fibonacci step numbers is a linear combination
of their shifted terms. The proof clears the three generating-function denominators and
compares coefficients.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29,
  Theorem 28, equation (34) (p. 19). The denominator equations are in §1 (p. 2).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=19>.
* The Lean proof follows the denominator-clearing argument of `fibStepGF_four` and uses
  `cast_compProdSum_fibStep` from
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFibTetraPenta

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted PowerSeries

-- Clear the three denominators and check the resulting polynomial identity.
private lemma fibStepGF_fib_tetra_penta :
    2 * (X ^ 6 * (fibStepGF 2 * fibStepGF 4 * fibStepGF 5)) =
      -(2 * (X ^ 1 * fibStepGF 4)) - 2 * (X ^ 3 * fibStepGF 4) +
        fibStepGF 5 + X ^ 3 * fibStepGF 5 - fibStepGF 2 + 2 * (X ^ 1 * fibStepGF 2) := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := by
    intro hm
    exact (X_ne_zero (R := ℚ)) (by simpa [hm] using (hD m).symm)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hD₀ 2) (hD₀ 4)) (hD₀ 5))
  calc
    _ = 2 * X ^ 6 * (D 2 * fibStepGF 2) * (D 4 * fibStepGF 4) * (D 5 * fibStepGF 5) := by ring
    _ = -2 * (X + X ^ 3) * D 2 * D 5 * (D 4 * fibStepGF 4) +
        (1 + X ^ 3) * D 2 * D 4 * (D 5 * fibStepGF 5) +
        (-1 + 2 * X) * D 4 * D 5 * (D 2 * fibStepGF 2) := by
      simp only [hD]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Triple convolution of the Fibonacci 2-, 4- and 5-step numbers.** Let $F_j$, $Q_j$ and $P_j$
be the Fibonacci $2$-, $4$- and $5$-step numbers, where the Fibonacci $k$-step numbers start
$0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative index being
$0$). For every natural number $n \ge 5$,

$$2 \sum_{k_1 + k_2 + k_3 = n - 5} F_{k_1} Q_{k_2} P_{k_3}
= -2Q_n - 2Q_{n-2} + P_{n+1} + P_{n-2} - F_{n+1} + 2F_n,$$

where the sum runs over all triples $(k_1, k_2, k_3)$ of natural numbers with
$k_1 + k_2 + k_3 = n - 5$.

The paper prints this identity with a factor $\tfrac{1}{2}$ on part of the right side.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 28. -/
theorem two_mul_compProdSum_fib_tetra_penta (n : ℕ)
    (hn : 5 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 2, fibStep 4, fibStep 5] i k) (n - 5) =
      -2 * fibStep 4 n - 2 * fibStep 4 (n - 2) +
        fibStep 5 (n + 1) + fibStep 5 (n - 2) - fibStep 2 (n + 1) +
        2 * fibStep 2 n := by
  have hn₆ : 6 ≤ n + 1 := by omega
  have h := congrArg (coeff (n + 1) (R := ℚ)) fibStepGF_fib_tetra_penta
  have h₀ (m : ℕ) : coeff (n + 1) (fibStepGF m) = (fibStep m (n + 1) : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 (n + 1)
  simp only [map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul_fibStepGF,
    h₀, Nat.add_sub_cancel, show n + 1 - 3 = n - 2 by omega] at h
  rw [coeff_X_pow_mul', ite_eq_left hn₆, show n + 1 - 6 = n - 5 by omega] at h
  have hs : (fun i k => ![fibStep 2, fibStep 4, fibStep 5] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 4, 5] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  rw [neg_mul]
  exact h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumFibTetraPenta
