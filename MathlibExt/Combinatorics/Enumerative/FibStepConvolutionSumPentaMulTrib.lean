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
# Convolution of the pentanacci and tribonacci numbers

For the tribonacci and pentanacci numbers (the Fibonacci `m`-step numbers for `m = 3` and `m = 5`),
the identity `(1 - X) (F⁽⁵⁾ - F⁽³⁾) = X³ (1 - X²) F⁽³⁾ F⁽⁵⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` and extracting a coefficient shows that consecutive
convolution values add up to `F⁽⁵⁾ₙ₊₄ - F⁽³⁾ₙ₊₄`. The closed form follows by induction, since the
pentanacci numbers satisfy a five-term recurrence and the tribonacci numbers a three-term one.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 9,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity for orders `3` and `5` after cancelling `1 - X`. -/
private lemma fibStepGF_sub_three_five :
    fibStepGF (3 + 2) - fibStepGF 3 =
      X ^ 3 * (1 + X) * (fibStepGF (3 + 2) * fibStepGF 3) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled 3 2
  linear_combination h

/-- The coefficient of a product of two Fibonacci step generating functions. -/
private lemma coeff_fibStepGF_mul (m q t : ℕ) :
    coeff t (fibStepGF m * fibStepGF q) =
      ∑ j ∈ Finset.range (t + 1), (fibStep m j : ℚ) * (fibStep q (t - j) : ℚ) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fibStepGF, coeff_mk]

private lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) :=
  coeff_mk ..

/-- The Fibonacci `m`-step numbers satisfy their defining recurrence. -/
private lemma fibStep_add_two (m n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) := by
  have h := congrArg (coeff (n + 2) (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum] at h
  simp only [coeff_X_pow_mul_fibStepGF, coeff_fibStepGF, coeff_X] at h
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  simpa [sub_eq_zero] using h

/-- Consecutive values of the convolution add up to a difference of pentanacci and tribonacci
numbers. -/
private lemma conv_succ_add_conv (t : ℕ) :
    ∑ j ∈ Finset.range (t + 2), fibStep 5 j * fibStep 3 (t + 1 - j) +
        ∑ j ∈ Finset.range (t + 1), fibStep 5 j * fibStep 3 (t - j) =
      fibStep 5 (t + 4) - fibStep 3 (t + 4) := by
  have hc := congrArg (coeff (t + 4) (R := ℚ)) fibStepGF_sub_three_five
  have h3 : 3 ≤ t + 4 := by omega
  rw [mul_assoc, coeff_X_pow_mul', add_mul, one_mul, map_sub, coeff_fibStepGF,
    coeff_fibStepGF, show t + 4 - 3 = t + 1 by omega] at hc
  simp only [h3, ↓reduceIte, map_add, coeff_succ_X_mul, coeff_fibStepGF_mul] at hc
  have hc' : (↑(fibStep 5 (t + 4)) : ℚ) - ↑(fibStep 3 (t + 4)) =
      ∑ j ∈ Finset.range (t + 2), (fibStep 5 j : ℚ) * (fibStep 3 (t + 1 - j) : ℚ) +
        ∑ j ∈ Finset.range (t + 1), (fibStep 5 j : ℚ) * (fibStep 3 (t - j) : ℚ) := hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  exact hc'.symm

/-- The pentanacci numbers satisfy a five-term recurrence. -/
private lemma penta_rec (n : ℕ) :
    fibStep 5 (n + 5) = fibStep 5 (n + 4) + fibStep 5 (n + 3) + fibStep 5 (n + 2) +
      fibStep 5 (n + 1) + fibStep 5 n := by
  have h := fibStep_add_two 5 (n + 3)
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- The pentanacci recurrence with a truncated index, valid at every `n`. -/
private lemma penta_rec' (n : ℕ) :
    fibStep 5 (n + 4) = fibStep 5 (n + 3) + fibStep 5 (n + 2) + fibStep 5 (n + 1) +
      fibStep 5 n + fibStep 5 (n - 1) := by
  rcases n with _ | n
  · decide
  · have := penta_rec n
    rw [show n + 1 - 1 = n by omega]
    linear_combination this

/-- The tribonacci numbers satisfy a three-term recurrence. -/
private lemma trib_rec (n : ℕ) :
    fibStep 3 (n + 4) = fibStep 3 (n + 3) + fibStep 3 (n + 2) + fibStep 3 (n + 1) := by
  have h := fibStep_add_two 3 (n + 2)
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- **Convolution of the pentanacci and tribonacci numbers.** Write $P_n$ for the pentanacci
numbers and $T_n$ for the tribonacci numbers (the Fibonacci $m$-step numbers $F^{(m)}_n$ with
$m = 5$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} P_j T_{n-j} = P_{n+3} + P_{n+1} + P_{n-1} - T_{n+3} - T_{n+1}$, where
$P_{n-1}$ is read as $P_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 9. -/
public theorem two_mul_sum_penta_mul_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 5 j * fibStep 3 (n - j) =
      fibStep 5 (n + 3) + fibStep 5 (n + 1) + fibStep 5 (n - 1) -
        fibStep 3 (n + 3) - fibStep 3 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs := conv_succ_add_conv n
    have c0 : 2 * ∑ j ∈ Finset.range (n + 1), fibStep 5 j * fibStep 3 (n - j) =
        fibStep 5 (n + 3) + fibStep 5 (n + 1) + fibStep 5 (n - 1) -
          fibStep 3 (n + 3) - fibStep 3 (n + 1) := ih
    have c1 : ∑ j ∈ Finset.range (n + 1 + 1), fibStep 5 j * fibStep 3 (n + 1 - j) +
        ∑ j ∈ Finset.range (n + 1), fibStep 5 j * fibStep 3 (n - j) =
        fibStep 5 (n + 4) - fibStep 3 (n + 4) := hs
    have r5 := penta_rec' n
    have r3 := trib_rec n
    change 2 * ∑ j ∈ Finset.range (n + 1 + 1), fibStep 5 j * fibStep 3 (n + 1 - j) =
      fibStep 5 (n + 4) + fibStep 5 (n + 2) + fibStep 5 (n + 1 - 1) -
        fibStep 3 (n + 4) - fibStep 3 (n + 2)
    rw [show n + 1 - 1 = n by omega]
    linear_combination 2 * c1 - c0 + r5 - r3

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
