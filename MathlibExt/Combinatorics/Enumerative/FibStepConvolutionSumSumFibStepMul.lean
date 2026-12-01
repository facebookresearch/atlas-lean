/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import all MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Iterated convolution of Fibonacci step numbers

For Fibonacci step numbers of orders `m` and `m + p`, the identity
`(1 - X) (F⁽ᵐ⁺ᵖ⁾ - F⁽ᵐ⁾) = Xᵐ (1 - Xᵖ) F⁽ᵐ⁾ F⁽ᵐ⁺ᵖ⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` replaces `1 - Xᵖ` by the geometric sum
`1 + X + ⋯ + Xᵖ⁻¹`, and extracting the coefficient at `n` gives the iterated convolution.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 3,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity of Theorem 3 after cancelling `1 - X`. -/
private lemma fibStepGF_sub_eq_geom (m p : ℕ) :
    fibStepGF (m + p) - fibStepGF m =
      X ^ m * (∑ k ∈ Finset.range p, X ^ k) * (fibStepGF m * fibStepGF (m + p)) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled m p
  have hg : (∑ k ∈ Finset.range p, (X : PowerSeries ℚ) ^ k) * (1 - X) = 1 - X ^ p :=
    geom_sum_mul_neg X p
  linear_combination h - X ^ m * (fibStepGF m * fibStepGF (m + p)) * hg

/-- The coefficient of a product of two Fibonacci step generating functions. -/
private lemma coeff_fibStepGF_mul (m q t : ℕ) :
    coeff t (fibStepGF m * fibStepGF q) =
      ∑ j ∈ Finset.range (t + 1), (fibStep m j : ℚ) * (fibStep q (t - j) : ℚ) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fibStepGF, coeff_mk]

/-- **Iterated convolution of Fibonacci $m$-step and $(m+p)$-step numbers.** Let $F^{(k)}_j$ be
the $j$-th Fibonacci $k$-step number: the sequence starts $F^{(k)}_0 = 0$, $F^{(k)}_1 = 1$, and each
later term is the sum of the $k$ terms before it (terms of negative index being $0$). For all
natural numbers $m$, $p$ and $n$ with $m \ge 1$ and $n \ge m$,

$$\sum_{k=0}^{p-1} \sum_{j=0}^{n-m-k} F^{(m)}_j \, F^{(m+p)}_{n-m-k-j} =
F^{(m+p)}_n - F^{(m)}_n,$$

where an inner sum whose upper limit $n - m - k$ is negative counts as $0$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 3. -/
public theorem sum_sum_fibStep_mul (m p n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (n - m - k + 1),
        fibStep m j * fibStep (m + p) (n - m - k - j) =
      fibStep (m + p) n - fibStep m n := by
  have _ := hm
  have _ := hn
  have hc := congrArg (coeff n (R := ℚ)) (fibStepGF_sub_eq_geom m p)
  rw [Finset.mul_sum, Finset.sum_mul, map_sub, map_sum] at hc
  simp only [← pow_add, coeff_X_pow_mul'] at hc
  simp only [fibStepGF, coeff_mk] at hc
  have h0 : fibStep m 0 = 0 := rfl
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [Nat.sub_sub]
    exact (coeff_fibStepGF_mul m (m + p) _).symm
  · rw [show n - m - k = 0 by omega]
    simp [h0]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
