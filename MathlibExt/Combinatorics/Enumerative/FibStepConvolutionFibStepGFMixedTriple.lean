/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

/-!
# Triple convolution with two consecutive Fibonacci step sequences

For natural numbers `m ≥ 1` and `p ≥ 1`, the generating functions `fibStepGF` of the
Fibonacci step numbers satisfy `X^m F^{(m)} F^{(m+1)} F^{(p)} = F^{(p)} F^{(m+1)} - F^{(p)} F^{(m)}`
in `ℚ⟦X⟧`. Comparing coefficients of degree `n ≥ m` expresses the triple convolution at
`n - m` as the difference of two double convolutions at `n`.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29, Theorem 25 (p. 18).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=18>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- The lower bounds match the source statement; the step-difference identity needs no hypothesis.
set_option linter.unusedVariables false in
/-- **Generating-function form of the triple convolution with two consecutive step sequences.**
For a natural number $s$ let $F^{(s)}(X) = \sum_{n \ge 0} F^{(s)}_n X^n$ be the ordinary
generating function, with rational coefficients, of the Fibonacci $s$-step numbers
$F^{(s)}_n$. For all natural numbers $m \ge 1$ and $p \ge 1$, the formal power series over
$\mathbb{Q}$ satisfy
$$
X^m F^{(m)}(X) F^{(m+1)}(X) F^{(p)}(X) = F^{(p)}(X) F^{(m+1)}(X) - F^{(p)}(X) F^{(m)}(X).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 25. -/
theorem fibStepGF_mixed_triple (m p : ℕ) (hm : 1 ≤ m)
    (hp : 1 ≤ p) :
    PowerSeries.X ^ m * fibStepGF m * fibStepGF (m + 1) *
        fibStepGF p =
      fibStepGF p * fibStepGF (m + 1) - fibStepGF p * fibStepGF m := by
  have hX : (1 - X : PowerSeries ℚ) ≠ 0 := fun h => by simpa using congrArg (coeff 0) h
  have hsub : fibStepGF (m + 1) - fibStepGF m = X ^ m * fibStepGF m * fibStepGF (m + 1) :=
    mul_left_cancel₀ hX (by linear_combination fibStepGF_sub_scaled m 1)
  linear_combination -fibStepGF p * hsub

/-- **Triple convolution of two consecutive Fibonacci step sequences with a third.** Write
$F^{(s)}_k$ for the Fibonacci $s$-step numbers, and write $\sum_{K(3,N)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For all natural numbers $m \ge 1$,
$p \ge 1$ and $n \ge m$,
$$
\sum_{K(3, n - m)} F^{(m)}_{k_1} F^{(m+1)}_{k_2} F^{(p)}_{k_3} =
\sum_{j=0}^{n} F^{(p)}_j F^{(m+1)}_{n-j} - \sum_{j=0}^{n} F^{(p)}_j F^{(m)}_{n-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 25. -/
theorem compProdSum_fibStep_triple (m p n : ℕ)
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hn : m ≤ n) :
    compProdSum (fun i k => ![fibStep m, fibStep (m + 1),
        fibStep p] i k) (n - m) =
      ∑ j ∈ Finset.range (n + 1),
          fibStep p j * fibStep (m + 1) (n - j) -
        ∑ j ∈ Finset.range (n + 1),
          fibStep p j * fibStep m (n - j) := by
  have h := congrArg (coeff n (R := ℚ)) (fibStepGF_mixed_triple m p hm hp)
  rw [mul_assoc (X ^ m), mul_assoc (X ^ m), coeff_X_pow_mul', ite_eq_left hn, map_sub,
    coeff_fibStepGF_mul, coeff_fibStepGF_mul] at h
  have hs : (fun i k => ![fibStep m, fibStep (m + 1), fibStep p] i k) =
      (fun (i : Fin 3) k => fibStep (![m, m + 1, p] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  exact h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
