/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.GFPFibCatalan

/-! # An integral representation of Fibonacci-type generalized Fibonacci polynomials

The even moments of an affine power on `[-1, 1]` give the binomial coefficients of the
Catalan identity. This argument needs no division by the square root of the discriminant.
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem integral_affine_pow (N : ℕ) (a b : ℝ) :
    (∫ y in (-1 : ℝ)..1, (a + y * b) ^ N) =
      ∑ k ∈ range (N + 1), ((N.choose k : ℝ) * a ^ (N - k) * b ^ k) *
        ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1)) := by
  have h (y : ℝ) : (a + y * b) ^ N = ∑ k ∈ range (N + 1),
      ((N.choose k : ℝ) * a ^ (N - k) * b ^ k) * y ^ k := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (f := fun k (y : ℝ) =>
    ((N.choose k : ℝ) * a ^ (N - k) * b ^ k) * y ^ k) (fun k _ =>
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable ..)]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow]

-- Only k = 2i contributes, and (N + 1) choose(N, 2i) / (2i + 1) = choose(N + 1, 2i + 1).
private theorem scaled_integral_affine_pow (N : ℕ) (a b : ℝ) :
    ((N : ℝ) + 1) / 2 * (∫ y in (-1 : ℝ)..1, (a + y * b) ^ N) =
      ∑ i ∈ range (N / 2 + 1), ((N + 1).choose (2 * i + 1) : ℝ) *
        a ^ (N - 2 * i) * (b ^ 2) ^ i := by
  rw [integral_affine_pow, mul_sum]
  symm
  refine sum_of_injOn (fun i ↦ 2 * i) ?_ ?_ ?_ ?_
  · intro i _ j _ hij
    change 2 * i = 2 * j at hij
    omega
  · intro i hi
    simp only [SetLike.mem_coe, mem_range] at hi ⊢
    omega
  · intro k hk h
    obtain ⟨i, rfl | rfl⟩ := k.even_or_odd'
    · exact (h ⟨i, mem_range.mpr (by have := mem_range.mp hk; omega), rfl⟩).elim
    · simp [pow_succ, pow_mul]
  · intro i _
    have hc : ((N : ℝ) + 1) * N.choose (2 * i) =
        (N + 1).choose (2 * i + 1) * ((2 * i : ℕ) + 1 : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N (2 * i)
    have hsign : (-1 : ℝ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [hsign, show (1 : ℝ) - -1 = 2 by norm_num, pow_mul b]
    field_simp
    linear_combination -a ^ (N - 2 * i) * (b ^ 2) ^ i * hc

/-- **Integral representation of Fibonacci-type generalized Fibonacci polynomials.** Let $d$ and
$g$ be polynomials with integer coefficients, and let $F_n$ be the generalized Fibonacci
polynomials defined by $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = d F_{n+1} + g F_n$. If $x$ is a real
number with $d(x)^2 + 4 g(x) \ge 0$, then for every $n \ge 2$,
$$F_n(x) = \frac{n}{2^n} \int_{-1}^{1} \left( d(x) + y \sqrt{d(x)^2 + 4 g(x)} \right)^{n-1} dy.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Proposition 5.1 (`fq-2024-florez11012023-prop-5.1`). -/
public theorem gfp_fib_eval_eq_integral (d g : ℤ[X]) (x : ℝ)
    (hx : 0 ≤ aeval x d ^ 2 + 4 * aeval x g) {n : ℕ} (hn : 2 ≤ n) :
    aeval x (generalizedFibonacciPolynomial 0 1 d g n) =
      n / 2 ^ n * ∫ y in (-1 : ℝ)..1,
        (aeval x d + y * Real.sqrt (aeval x d ^ 2 + 4 * aeval x g)) ^ (n - 1) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpoly := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ℝ) (gfp_fib_catalan d g (N + 1))
  simp only [Nat.add_sub_cancel, map_mul, map_pow, map_ofNat, map_sum, map_natCast,
    map_add] at hpoly
  have hint := scaled_integral_affine_pow N (aeval x d) (Real.sqrt (aeval x d ^ 2 + 4 * aeval x g))
  rw [Real.sq_sqrt hx] at hint
  rw [add_comm (4 * aeval x g) (aeval x d ^ 2)] at hpoly
  simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
  field_simp
  simp_rw [show ∀ i, N + 1 - 2 * i - 1 = N - 2 * i by intro i; omega] at hpoly
  linear_combination 2 * hpoly - 2 * hint

end MetaMathlibExt
