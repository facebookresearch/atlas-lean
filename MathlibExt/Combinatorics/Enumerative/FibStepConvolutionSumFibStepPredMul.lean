/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Convolution of consecutive Fibonacci step numbers

Write `A = F⁽ᵏ⁺¹⁾` and `B = F⁽ᵏ⁺²⁾` for the generating functions of two consecutive orders. Clearing
their denominators gives `(1 - 2X) A B = X A - X² B`. Dividing by `1 - 2X`, that is, multiplying by
the series `∑ 2ⁿ Xⁿ`, and extracting the coefficient at `n` gives the convolution.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 12,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) :=
  coeff_mk ..

/-- The series `∑ 2ⁿ Xⁿ`. -/
private noncomputable def twoPowGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (2 : ℚ) ^ n

private lemma twoPowGF_denom : (1 - 2 * X) * twoPowGF = 1 := by
  have e : (1 - 2 * X) * twoPowGF = twoPowGF - X * twoPowGF - X * twoPowGF := by ring
  rw [e]
  ext n
  rcases n with _ | n
  · simp [twoPowGF]
  · simp only [map_sub, coeff_succ_X_mul, twoPowGF, coeff_mk, coeff_one]
    simp
    ring

private lemma denom_geom (k : ℕ) :
    (1 - X) * (1 - ∑ j ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ j) =
      1 - 2 * X + X ^ (k + 1) := by
  have h := geom_sum_Ico_mul_neg (X : PowerSeries ℚ) (show 1 ≤ k + 1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  rw [mul_sub, mul_one, mul_comm, h]
  ring

/-- `1 - S` is nonzero when the series `S` has zero constant coefficient. -/
private lemma one_sub_ne_zero_of_constantCoeff {S : PowerSeries ℚ}
    (h : PowerSeries.constantCoeff S = 0) : (1 - S) ≠ 0 := by
  intro h'
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h'
  simp [h] at this

/-- The generating-function identity for two consecutive orders. -/
private lemma consecutive_mul (k : ℕ) :
    (1 - 2 * X) * (fibStepGF (k + 1) * fibStepGF (k + 2)) =
      X * fibStepGF (k + 1) - X * (X * fibStepGF (k + 2)) := by
  have hA := one_sub_sum_X_pow_mul_fibStepGF (k + 1)
  have hB := one_sub_sum_X_pow_mul_fibStepGF (k + 2)
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)] at hB
  have hD := denom_geom (k + 1)
  have hS : PowerSeries.constantCoeff
      (∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp [this]
  have h1 : (1 - ∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j) ≠ 0 :=
    one_sub_ne_zero_of_constantCoeff hS
  have h2 : (1 - (∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j + X ^ (k + 2))) ≠ 0 :=
    one_sub_ne_zero_of_constantCoeff (by rw [map_add, hS]; simp)
  apply mul_left_cancel₀ (mul_ne_zero h1 h2)
  linear_combination
    ((1 - 2 * X) * ((1 - (∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j + X ^ (k + 2))) *
      fibStepGF (k + 2)) - X * (1 - (∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j +
        X ^ (k + 2)))) * hA +
    ((1 - 2 * X) * X + X ^ 2 * (1 - ∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j)) * hB -
    X ^ 2 * hD

/-- **Convolution of the $(m-1)$-step and $m$-step Fibonacci numbers against powers of two.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all
natural numbers $m \ge 2$ and $n \ge 2$,
$$\sum_{j=0}^{n} F^{(m-1)}_j F^{(m)}_{n-j} =
\sum_{j=0}^{n-2} 2^j \bigl(F^{(m-1)}_{n-1-j} - F^{(m)}_{n-2-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 12. -/
public theorem sum_fibStep_pred_mul (m n : ℕ) (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        fibStep (m - 1) j * fibStep m (n - j) =
      ∑ j ∈ Finset.range (n - 1), 2 ^ j *
        (fibStep (m - 1) (n - 1 - j) - fibStep m (n - 2 - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega]
  have hH : fibStepGF (k + 1) * fibStepGF (k + 2) =
      twoPowGF * (X * fibStepGF (k + 1) - X * (X * fibStepGF (k + 2))) := by
    linear_combination (-(fibStepGF (k + 1) * fibStepGF (k + 2))) * twoPowGF_denom +
      twoPowGF * consecutive_mul k
  generalize hG : X * fibStepGF (k + 1) - X * (X * fibStepGF (k + 2)) = G at hH
  have hG2 : ∀ t, coeff (t + 2) G =
      (fibStep (k + 1) (t + 1) : ℚ) - (fibStep (k + 2) t : ℚ) := fun t => by
    rw [← hG]
    simp only [map_sub, coeff_succ_X_mul, coeff_fibStepGF]
  have hG1 : coeff 1 G = 0 := by
    rw [← hG]
    simp only [map_sub, coeff_succ_X_mul, coeff_fibStepGF]
    simp [fibStep, fibStepSeq]
  have hG0 : coeff 0 G = 0 := by
    rw [← hG]
    simp
  have hc := congrArg (coeff (s + 2) (R := ℚ)) hH
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [coeff_fibStepGF, twoPowGF, coeff_mk, Nat.succ_eq_add_one] at hc
  rw [Finset.sum_range_succ (fun x => (2 : ℚ) ^ x * coeff (s + 2 - x) G) (s + 2),
    Finset.sum_range_succ (fun x => (2 : ℚ) ^ x * coeff (s + 2 - x) G) (s + 1),
    show s + 2 - (s + 2) = 0 by omega, show s + 2 - (s + 1) = 1 by omega, hG1, hG0,
    mul_zero, mul_zero, add_zero, add_zero] at hc
  have hc2 : ∑ x ∈ Finset.range (s + 1), (2 : ℚ) ^ x * coeff (s + 2 - x) G =
      ∑ x ∈ Finset.range (s + 1), (2 : ℚ) ^ x *
        ((fibStep (k + 1) (s + 1 - x) : ℚ) - (fibStep (k + 2) (s - x) : ℚ)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_range.mp hx
    rw [show s + 2 - x = (s - x) + 2 by omega, hG2, show s - x + 1 = s + 1 - x by omega]
  rw [hc2] at hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  exact hc

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
