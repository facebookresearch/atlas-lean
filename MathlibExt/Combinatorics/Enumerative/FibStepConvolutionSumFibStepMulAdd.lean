/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Convolution with consecutive sums of Fibonacci step numbers

For Fibonacci step numbers of orders `m` and `m + 2`, the identity
`(1 - X) (F⁽ᵐ⁺²⁾ - F⁽ᵐ⁾) = Xᵐ (1 - X²) F⁽ᵐ⁾ F⁽ᵐ⁺²⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` replaces `1 - X²` by `1 + X`, and the coefficient at `n`
of `Xᵐ (1 + X) F⁽ᵐ⁾ F⁽ᵐ⁺²⁾` is the convolution with consecutive sums of the order `m + 2` numbers.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 4,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity of Corollary 4 after cancelling `1 - X`. -/
private lemma fibStepGF_sub_two (m : ℕ) :
    fibStepGF (m + 2) - fibStepGF m =
      X ^ m * (1 + X) * (fibStepGF m * fibStepGF (m + 2)) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled m 2
  linear_combination h

/-- **Coefficients of the Fibonacci step generating function.** The coefficient of degree
$n$ in the $m$-step generating function is the $n$-th Fibonacci $m$-step number. -/
public lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) := by
  simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF m 0 n

/-- **Coefficients of a product of Fibonacci step generating functions.** The degree-`t`
coefficient of the product for orders `m` and `q` is their convolution at `t`. -/
public lemma coeff_fibStepGF_mul (m q t : ℕ) :
    coeff t (fibStepGF m * fibStepGF q) =
      ∑ j ∈ Finset.range (t + 1), (fibStep m j : ℚ) * (fibStep q (t - j) : ℚ) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_fibStepGF]

/-- **Convolution of the $m$-step Fibonacci numbers with consecutive sums of the
$(m+2)$-step ones.** Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$,
$F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms before it, terms at negative
indices being $0$). For all natural numbers $m \ge 1$ and $n \ge m$,
$$\sum_{j=0}^{n-m-1} F^{(m)}_j \bigl(F^{(m+2)}_{n-m-j} + F^{(m+2)}_{n-m-j-1}\bigr) =
F^{(m+2)}_n - F^{(m)}_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 4. -/
public theorem sum_fibStep_mul_add (m n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m), fibStep m j *
        (fibStep (m + 2) (n - m - j) +
          fibStep (m + 2) (n - m - j - 1)) =
      fibStep (m + 2) n - fibStep m n := by
  have _ := hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hc := congrArg (coeff (m + t) (R := ℚ)) (fibStepGF_sub_two m)
  rw [mul_assoc, coeff_X_pow_mul'] at hc
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, add_mul, one_mul, map_sub,
    map_add, coeff_fibStepGF] at hc
  have h0' : fibStep (m + 2) 0 = 0 := rfl
  rw [Nat.add_sub_cancel_left]
  refine Int.cast_injective (α := ℚ) ?_
  cases t with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, Int.cast_zero,
      Int.cast_sub] at hc ⊢
    rw [hc]
    simp [coeff_fibStepGF_mul, h0']
  | succ t =>
    rw [coeff_succ_X_mul, coeff_fibStepGF_mul, coeff_fibStepGF_mul] at hc
    push_cast
    rw [hc, Finset.sum_range_succ _ (t + 1)]
    simp only [mul_add, Finset.sum_add_distrib, Nat.sub_self, h0', Int.cast_zero, mul_zero,
      add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + 1 - j - 1 = t - j by omega]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
