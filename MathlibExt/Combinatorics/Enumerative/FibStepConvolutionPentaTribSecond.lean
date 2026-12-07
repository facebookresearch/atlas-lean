/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Pentanacci–tribonacci convolution, second closed form

For every natural number `n`, twice the convolution of the pentanacci and tribonacci numbers
at `n` is a linear combination of shifted terms of the two sequences. We prove the corresponding
formal power series identity by clearing the two denominators, then take the coefficient at
`n + 7`. The polynomial `X - X^2 + X^3` corrects the initial coefficients introduced by the shifts.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, pp. 1–29, Corollary 18
  (second identity), p. 13, <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
  The proof here uses the generating functions from Section 1, p. 2, directly, not the
  alternating sum formula cited in the paper's proof.
* The Lean proof uses `one_sub_sum_X_pow_mul_fibStepGF` and `coeff_X_pow_mul_fibStepGF`
  from `FibStepConvolution`.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma penta_trib_series :
    X ^ 7 * (C 2 * (fibStepGF 5 * fibStepGF 3)) =
      -fibStepGF 5 + C 2 * (X * fibStepGF 5) - X ^ 2 * fibStepGF 5 +
        C 2 * (X ^ 3 * fibStepGF 5) + X ^ 4 * fibStepGF 5 - X ^ 3 * fibStepGF 3 +
        X ^ 5 * fibStepGF 3 + (X - X ^ 2 + X ^ 3) := by
  let x : PowerSeries ℚ := X
  let d₃ := 1 - x - x ^ 2 - x ^ 3
  let d₅ := d₃ - x ^ 4 - x ^ 5
  have h₃ : d₃ * fibStepGF 3 = x := by
    have h := one_sub_sum_X_pow_mul_fibStepGF 3
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
    convert h using 2
    simp [d₃, x]
    ring
  have h₅ : d₅ * fibStepGF 5 = x := by
    have h := one_sub_sum_X_pow_mul_fibStepGF 5
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide] at h
    convert h using 2
    simp [d₅, d₃, x]
    ring
  have hne : d₅ * d₃ ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℚ)) h
    simp [d₅, d₃, x] at hc
  have hC : C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat _ _
  apply mul_left_cancel₀ hne
  change d₅ * d₃ * (x ^ 7 * (C 2 * (fibStepGF 5 * fibStepGF 3))) = _
  calc
    _ = C 2 * x ^ 7 * ((d₅ * fibStepGF 5) * (d₃ * fibStepGF 3)) := by ring
    _ = C 2 * x ^ 9 := by rw [h₅, h₃]; ring
    _ = _ := by
      symm
      calc
        _ = (-1 + C 2 * x - x ^ 2 + C 2 * x ^ 3 + x ^ 4) * d₃ * (d₅ * fibStepGF 5) +
            (-x ^ 3 + x ^ 5) * d₅ * (d₃ * fibStepGF 3) +
            d₅ * d₃ * (x - x ^ 2 + x ^ 3) := by ring
        _ = _ := by rw [h₅, h₃, hC]; dsimp [d₅, d₃]; ring

/-- **Convolution of the pentanacci and tribonacci numbers, second closed form.** Write $P_n$ for
the pentanacci numbers and $T_n$ for the tribonacci numbers (the Fibonacci $m$-step numbers
$F^{(m)}_n$ with $m = 5$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} P_j T_{n-j} = -P_{n+7} + 2P_{n+6} - P_{n+5} + 2P_{n+4} + P_{n+3} - T_{n+4} +
T_{n+2}$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 18. -/
public theorem two_mul_sum_penta_mul_trib' (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 5 j * fibStep 3 (n - j) =
      -fibStep 5 (n + 7) + 2 * fibStep 5 (n + 6) -
        fibStep 5 (n + 5) + 2 * fibStep 5 (n + 4) +
        fibStep 5 (n + 3) - fibStep 3 (n + 4) + fibStep 3 (n + 2) := by
  have h := congrArg (coeff (n + 7) (R := ℚ)) penta_trib_series
  rw [coeff_X_pow_mul] at h
  have hzero : coeff (n + 7) ((X : PowerSeries ℚ) - X ^ 2 + X ^ 3) = 0 := by
    simp [coeff_X, coeff_X_pow, show n + 7 ≠ 1 by omega, show n + 7 ≠ 2 by omega,
      show n + 7 ≠ 3 by omega]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_succ_X_mul,
    coeff_X_pow_mul_fibStepGF, hzero, add_zero] at h
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fibStepGF, coeff_mk] at h
  exact_mod_cast h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
