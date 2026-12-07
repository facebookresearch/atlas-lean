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
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionFibStepGFMixedTriple
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

/-!
# Triple convolutions with tribonacci and tetranacci factors

For natural numbers `n ≥ 7`, twice the sum over triples of nonnegative integers with
sum `n - 7` of the products of the tribonacci, tetranacci and pentanacci numbers is a linear
combination of their shifted terms. The proof clears three generating-function denominators
and compares coefficients. For natural numbers `n ≥ 2`, the triple convolution of the Fibonacci,
tribonacci and tetranacci numbers at `n - 2` also has two double-convolution forms, obtained
by extracting coefficients from two instances of the mixed-triple generating-function identity.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29,
  Theorem 27 (p. 18). The denominator equations are in §1 (p. 2).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=18>.
  The two forms for orders 2, 3 and 4 are Corollary 36 (p. 22); the proof uses
  the mixed-triple generating-function identity of Theorem 25 (p. 18).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=22>.
* The Lean proof follows the denominator-clearing argument of `fibStepGF_four` and uses
  `cast_compProdSum_fibStep` from
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- Clear the three denominators and check the resulting polynomial identity.
private lemma fibStepGF_trib_tetra_penta :
    2 * (X ^ 7 * (fibStepGF 3 * fibStepGF 4 * fibStepGF 5)) =
      fibStepGF 5 + X ^ 2 * fibStepGF 5 + X ^ 4 * fibStepGF 5 +
        fibStepGF 3 - X ^ 2 * fibStepGF 3 - 2 * fibStepGF 4 := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := one_sub_sum_X_pow_ne_zero m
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

/-- **Two convolution forms of the Fibonacci–tribonacci–tetranacci triple sum.** Write $F_k$,
$T_k$ and $Q_k$ for the Fibonacci $2$-, $3$- and $4$-step numbers, and write $\sum_{K(3,N)}$ for
a sum over all $(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For every natural
number $n \ge 2$,
$$
\sum_{K(3, n - 2)} F_{k_1} T_{k_2} Q_{k_3} = \sum_{j=0}^{n} (T_j - F_j) Q_{n-j} =
\sum_{j=0}^{n+1} F_{n+1-j} (Q_j - T_j).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 36. -/
theorem compProdSum_fib_trib_tetra_eq (n : ℕ)
    (hn : 2 ≤ n) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k)
          (n - 2) =
        ∑ j ∈ Finset.range (n + 1),
          (fibStep 3 j - fibStep 2 j) * fibStep 4 (n - j) ∧
      compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k)
          (n - 2) =
        ∑ j ∈ Finset.range (n + 2),
          fibStep 2 (n + 1 - j) * (fibStep 4 j - fibStep 3 j) := by
  have h₂ : X ^ 2 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) =
      fibStepGF 3 * fibStepGF 4 - fibStepGF 2 * fibStepGF 4 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      fibStepGF_mixed_triple 2 4 (by decide) (by decide)
  have h₃ : X ^ 3 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) =
      fibStepGF 4 * fibStepGF 2 - fibStepGF 3 * fibStepGF 2 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      fibStepGF_mixed_triple 3 2 (by decide) (by decide)
  have hc₂ := congrArg (coeff n (R := ℚ)) h₂
  have hc₃ := congrArg (coeff (n + 1) (R := ℚ)) h₃
  rw [coeff_X_pow_mul', ite_eq_left hn] at hc₂
  rw [coeff_X_pow_mul', ite_eq_left (show 3 ≤ n + 1 by omega),
    show n + 1 - 3 = n - 2 by omega] at hc₃
  simp only [map_sub, coeff_fibStepGF_mul, ← Finset.sum_sub_distrib] at hc₂ hc₃
  simp only [← sub_mul] at hc₂ hc₃
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 3, 4] i) k) := by
    funext i k
    fin_cases i <;> rfl
  simp only [hs]
  constructor <;> apply Int.cast_injective (α := ℚ) <;> push_cast <;>
    rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  · exact hc₂
  · refine hc₃.trans (Finset.sum_congr (congrArg Finset.range (Nat.add_assoc n 1 1)) ?_)
    intro j _
    exact mul_comm _ _

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
