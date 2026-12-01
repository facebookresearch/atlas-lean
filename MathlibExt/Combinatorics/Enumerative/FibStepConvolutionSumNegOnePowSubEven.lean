/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import all MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Alternating sums of differences of Fibonacci step numbers

For Fibonacci step numbers of orders `a` and `a + 2`, the difference of their generating functions
is `Xᵃ (1 + X) F⁽ᵃ⁾ F⁽ᵃ⁺²⁾`. Its coefficients are therefore sums of two consecutive convolution
values, so their alternating partial sums telescope to a single convolution value.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 15,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity for orders `a` and `a + 2` after cancelling `1 - X`. -/
private lemma fibStepGF_sub_two (a : ℕ) :
    fibStepGF (a + 2) - fibStepGF a =
      X ^ a * (1 + X) * (fibStepGF (a + 2) * fibStepGF a) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled a 2
  linear_combination h

private lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) :=
  coeff_mk ..

/-- The convolution of the Fibonacci step numbers of orders `a + 2` and `a`. -/
private def convSum (a t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t + 1), (fibStep (a + 2) j : ℚ) * (fibStep a (t - j) : ℚ)

private lemma coeff_prod (a t : ℕ) :
    coeff t (fibStepGF (a + 2) * fibStepGF a) = convSum a t := by
  simp only [convSum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_fibStepGF]

private lemma convSum_zero (a : ℕ) : convSum a 0 = 0 := by
  simp [convSum, fibStep, fibStepSeq]

/-- Coefficients of the difference below and at the order. -/
private lemma coeff_diff_le (a N : ℕ) (hN : N ≤ a) :
    (fibStep (a + 2) N : ℚ) - fibStep a N = 0 := by
  have hc := congrArg (coeff N (R := ℚ)) (fibStepGF_sub_two a)
  rw [map_sub, coeff_fibStepGF, coeff_fibStepGF, mul_assoc, coeff_X_pow_mul', add_mul, one_mul]
    at hc
  rcases Nat.lt_or_ge N a with h | h
  · rw [hc]
    simp [Nat.not_le.mpr h]
  · have hNa : N = a := le_antisymm hN h
    subst hNa
    rw [hc]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, map_add, coeff_zero_X_mul, coeff_prod,
      convSum_zero, add_zero]

/-- Coefficients of the difference above the order. -/
private lemma coeff_diff_gt (a r : ℕ) :
    (fibStep (a + 2) (a + 1 + r) : ℚ) - fibStep a (a + 1 + r) =
      convSum a (r + 1) + convSum a r := by
  have hc := congrArg (coeff (a + 1 + r) (R := ℚ)) (fibStepGF_sub_two a)
  rw [map_sub, coeff_fibStepGF, coeff_fibStepGF, mul_assoc, coeff_X_pow_mul', add_mul, one_mul]
    at hc
  rw [hc]
  simp only [show a ≤ a + 1 + r by omega, ↓reduceIte, show a + 1 + r - a = r + 1 by omega,
    map_add, coeff_succ_X_mul, coeff_prod]

/-- The alternating partial sums of the differences telescope to a convolution value. -/
private lemma alt_sum (a r : ℕ) :
    ∑ j ∈ Finset.range (a + 1 + r),
        (-1 : ℚ) ^ j * ((fibStep (a + 2) j : ℚ) - fibStep a j) =
      (-1) ^ (a + 1 + r + 1) * convSum a r := by
  induction r with
  | zero =>
    rw [Finset.sum_eq_zero, convSum_zero, mul_zero]
    intro j hj
    rw [coeff_diff_le a j (by have := Finset.mem_range.mp hj; omega), mul_zero]
  | succ r ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, coeff_diff_gt]
    ring

/-- **Alternating sum of differences of $2m$-step and $(2m-2)$-step Fibonacci numbers.** Write
$F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later
term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all natural
numbers $m \ge 2$ and $n \ge 2m - 1$,
$$\sum_{j=0}^{n-1} (-1)^j \bigl(F^{(2m)}_j - F^{(2m-2)}_j\bigr) =
(-1)^{n+1} \sum_{j=0}^{n-2m+1} F^{(2m)}_j F^{(2m-2)}_{n-2m+1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 15. -/
public theorem sum_neg_one_pow_sub_even (m n : ℕ)
    (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
        (fibStep (2 * m) j - fibStep (2 * m - 2) j) =
      (-1 : ℤ) ^ (n + 1) *
        ∑ j ∈ Finset.range (n - 2 * m + 2),
          fibStep (2 * m) j * fibStep (2 * m - 2) (n - 2 * m + 1 - j) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn' : 2 * q + 3 ≤ n := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'
  have h1 : 2 * (q + 2) = (2 * q + 2) + 2 := by ring
  have h2 : 2 * (q + 2) - 2 = 2 * q + 2 := by omega
  refine Int.cast_injective (α := ℚ) ?_
  have key := alt_sum (2 * q + 2) r
  rcases r with _ | r
  · have h5 : 2 * q + 3 + 0 - 2 * (q + 2) + 1 = 1 := by omega
    have h6 : 2 * q + 3 + 0 - 2 * (q + 2) + 2 = 2 := by omega
    rw [h5, h6, h2, h1]
    push_cast
    rw [show 2 * q + 3 + 0 = 2 * q + 2 + 1 + 0 by ring, key, convSum_zero]
    simp [Finset.sum_range_succ, fibStep, fibStepSeq]
  · have h3 : 2 * q + 3 + (r + 1) - 2 * (q + 2) + 2 = r + 2 := by omega
    have h4 : 2 * q + 3 + (r + 1) - 2 * (q + 2) + 1 = r + 1 := by omega
    rw [h3, h4, h2, h1]
    push_cast
    rw [show 2 * q + 3 + (r + 1) = 2 * q + 2 + 1 + (r + 1) by ring, key, convSum]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
