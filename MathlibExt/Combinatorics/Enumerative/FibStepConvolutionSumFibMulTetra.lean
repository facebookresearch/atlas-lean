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
# Convolution of the Fibonacci and tetranacci numbers

For the Fibonacci and tetranacci numbers (the Fibonacci `m`-step numbers for `m = 2` and `m = 4`),
the identity `(1 - X) (F⁽⁴⁾ - F⁽²⁾) = X² (1 - X²) F⁽²⁾ F⁽⁴⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` and extracting a coefficient shows that consecutive
convolution values add up to `F⁽⁴⁾ₙ₊₃ - F⁽²⁾ₙ₊₃`. The closed form follows by induction, since the
tetranacci numbers satisfy a four-term recurrence.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollaries 9 and 16,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity for orders `m` and `m + 2` after cancelling `1 - X`. -/
private lemma fibStepGF_sub_two (m : ℕ) :
    fibStepGF (m + 2) - fibStepGF m =
      X ^ m * (1 + X) * (fibStepGF m * fibStepGF (m + 2)) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled m 2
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

/-- Consecutive values of the convolution add up to a difference of tetranacci and Fibonacci
numbers. -/
private lemma conv_succ_add_conv (t : ℕ) :
    ∑ j ∈ Finset.range (t + 2), fibStep 2 j * fibStep 4 (t + 1 - j) +
        ∑ j ∈ Finset.range (t + 1), fibStep 2 j * fibStep 4 (t - j) =
      fibStep 4 (t + 3) - fibStep 2 (t + 3) := by
  have hc := congrArg (coeff (t + 3) (R := ℚ)) (fibStepGF_sub_two 2)
  rw [mul_assoc, coeff_X_pow_mul', add_mul, one_mul, map_sub, map_add, coeff_fibStepGF,
    coeff_fibStepGF, show t + 3 - 2 = t + 1 by omega, coeff_succ_X_mul, coeff_fibStepGF_mul,
    coeff_fibStepGF_mul] at hc
  have hc' : (↑(fibStep 4 (t + 3)) : ℚ) - ↑(fibStep 2 (t + 3)) =
      ∑ j ∈ Finset.range (t + 2), (fibStep 2 j : ℚ) * (fibStep 4 (t + 1 - j) : ℚ) +
        ∑ j ∈ Finset.range (t + 1), (fibStep 2 j : ℚ) * (fibStep 4 (t - j) : ℚ) := by
    simpa using hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  exact hc'.symm

/-- The tetranacci numbers satisfy a four-term recurrence. -/
private lemma tetra_rec (n : ℕ) :
    fibStep 4 (n + 4) =
      fibStep 4 (n + 3) + fibStep 4 (n + 2) + fibStep 4 (n + 1) + fibStep 4 n := by
  have h := fibStep_add_two 4 (n + 2)
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- The Fibonacci numbers satisfy a two-term recurrence. -/
private lemma fib_rec (n : ℕ) : fibStep 2 (n + 2) = fibStep 2 (n + 1) + fibStep 2 n := by
  have h := fibStep_add_two 2 n
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Nat.add_one_sub_one, Finset.sum_singleton, add_tsub_cancel_right] at h
  exact h

/-- **Convolution of the Fibonacci and tetranacci numbers.** Write $F_n$ and $Q_n$ for the
Fibonacci and tetranacci numbers, that is, the Fibonacci $m$-step numbers $F^{(m)}_n$ for
$m = 2, 4$ ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms
before it, terms at negative indices being $0$). For every natural number $n$,
$$\sum_{j=0}^{n} F_j Q_{n-j} = Q_{n+1} + Q_{n-1} - F_{n+1},$$
where for $n = 0$ the term $Q_{n-1}$ is $Q_0 = 0$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollaries 9 and 16. -/
public theorem sum_fib_mul_tetra (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 4 (n - j) =
      fibStep 4 (n + 1) + fibStep 4 (n - 1) - fibStep 2 (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    have hs := conv_succ_add_conv (n + 1)
    have c1 : ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 - j) =
        fibStep 4 (n + 2) + fibStep 4 n - fibStep 2 (n + 2) := by
      have := ih2
      rwa [show n + 1 - 1 = n by omega] at this
    have c2 : ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 + 1 - j) +
        ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 - j) =
        fibStep 4 (n + 4) - fibStep 2 (n + 4) := hs
    have r4 := tetra_rec n
    have r2 := fib_rec (n + 2)
    have e : n + 2 - 1 = n + 1 := by omega
    rw [e]
    change ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 + 1 - j) =
      fibStep 4 (n + 3) + fibStep 4 (n + 1) - fibStep 2 (n + 3)
    linear_combination c2 - c1 + r4 - r2

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
