/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RFibonacciPolynomialBinet
public import MathlibExt.NumberTheory.RLucasPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Binet formula for the r-Lucas polynomials

The Lucas sequence is a difference of two consecutive Fibonacci-type sequences. Lagrange
interpolation supplies the zeroth root moment, completing the existing positive-index Binet
formula even when the characteristic polynomial has a simple zero root.
Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences Linked
with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, Theorem 1.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

private theorem rFibonacciPolynomial_power_le {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (j : ℕ) (hj : j ≤ r) :
    rFibonacciPolynomial r x y (j + 1) = x ^ j := by
  rcases lt_or_eq_of_le hj with h | h
  · exact rFibonacciPolynomial_succ_of_lt x y h
  · subst j
    have hu : rFibonacciPolynomial r x y r = x ^ (r - 1) := by
      simpa only [Nat.sub_add_cancel hr] using
        rFibonacciPolynomial_succ_of_lt (r := r) (n := r - 1) x y (by omega)
    rw [rFibonacciPolynomial_succ_of_le x y le_rfl, Nat.sub_self,
      rFibonacciPolynomial_zero, mul_zero, add_zero, hu, ← pow_succ', Nat.sub_add_cancel hr]

/-- Let $x,y$ belong to a field and let $r,s$ be natural numbers with $r\ge 1$.
Writing $U_n$ for the $r$-Fibonacci polynomial at $(x,y)$ and $V_n$ for its Lucas companion
with parameter $s$, every natural number $n$ satisfies $V_n=(s+1)U_{n+1}-s x U_n$. -/
theorem rLucasPolynomial_eq_fibonacci_difference {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) (x y : K) (n : ℕ) :
    rLucasPolynomial r s x y n =
      (s + 1) * rFibonacciPolynomial r x y (n + 1) - s * x * rFibonacciPolynomial r x y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [rLucasPolynomial_zero, rFibonacciPolynomial_zero,
        rFibonacciPolynomial_succ_of_lt x y (by omega : 0 < r)]
    | succ k =>
      by_cases hk : k < r
      · rw [rLucasPolynomial_succ_of_lt s x y hk,
          rFibonacciPolynomial_power_le hr x y (k + 1) (by omega),
          rFibonacciPolynomial_power_le hr x y k (by omega), pow_succ']
        ring
      · have hkr : r ≤ k := Nat.le_of_not_gt hk
        rw [rLucasPolynomial_succ_of_le s x y hkr, ih k (by omega), ih (k - r) (by omega),
          rFibonacciPolynomial_succ_of_le (n := k + 1) x y (by omega),
          rFibonacciPolynomial_succ_of_le (n := k) x y hkr]
        rw [show k + 1 - r = k - r + 1 by omega]
        ring

private theorem fibonacci_binet_zero {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = ∏ k, (X - C (α k))) :
    ∑ k, (1 : K) / ((r + 1) * α k - r * x) = 0 := by
  classical
  have hnodal : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) =
      Lagrange.nodal Finset.univ α := hP
  let d (k : Fin (r + 1)) : K := ∏ j ∈ Finset.univ.erase k, (α k - α j)
  have hweight (k : Fin (r + 1)) :
      d k = α k ^ (r - 1) * (((r : K) + 1) * α k - r * x) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := α)
      (Finset.mem_univ k)
    rw [← hnodal, Lagrange.eval_nodal] at h
    rw [← show _ = d k from h]
    simp only [derivative_sub, derivative_X_pow_succ, derivative_C_mul_X_pow, derivative_C,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hp : α k ^ r = α k ^ (r - 1) * α k := by
      simpa only [Nat.sub_add_cancel hr] using pow_succ (α k) (r - 1)
    rw [hp]
    ring
  have hne (k : Fin (r + 1)) : α k ^ (r - 1) ≠ 0 := by
    have hd : d k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hα he).symm)
    rw [hweight] at hd
    exact (mul_ne_zero_iff.mp hd).1
  have hz : (∑ k, α k ^ (r - 1) / d k) = 0 := by
    have h := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn
      (P := (X : K[X]) ^ (r - 1)) (by
        simpa only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
          WithBot.coe_lt_coe] using (by omega : r - 1 < r + 1))
    simpa only [d, eval_pow, eval_X, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, coeff_X_pow, ite_eq_right (by omega : r ≠ r - 1)] using h.symm
  calc
    _ = ∑ k, α k ^ (r - 1) / d k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hweight]
      simpa only [mul_one, Nat.cast_add, Nat.cast_one] using
        (mul_div_mul_left (1 : K) (((r : K) + 1) * α k - r * x) (hne k)).symm
    _ = 0 := hz

private theorem fibonacci_binet_all {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = ∏ k, (X - C (α k))) (n : ℕ) :
    rFibonacciPolynomial r x y n = ∑ k, α k ^ n / ((r + 1) * α k - r * x) := by
  cases n with
  | zero =>
    simpa only [rFibonacciPolynomial_zero, pow_zero] using
      (fibonacci_binet_zero hr x y α hα hP).symm
  | succ n => exact rFibonacciPolynomial_eq_sum_roots hr x y α hα hP n

/-- **Binet formula for the $r$-Lucas polynomials (distinct zeros).** Let $K$ be a field, let
$r \ge 1$ and $s$ be natural numbers, and let $x, y \in K$. Suppose that
$t^{r+1} - x t^r - y = \prod_{k=0}^{r} (t - \alpha_k)$ in $K[t]$, where
$\alpha_0, \dots, \alpha_r \in K$ are pairwise distinct. Then for every $n \ge 0$ the
$r$-Lucas polynomials of type $s$ satisfy
$$V^{(r,s)}_n(x, y) = \sum_{k=0}^{r} \frac{\alpha_k^n ((s+1)\alpha_k - s x)}{(r+1)\alpha_k - r x}.$$

The paper takes $1 \le s \le r$; the identity holds for every $s$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
theorem rLucasPolynomial_eq_sum_roots {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = ∏ k, (Polynomial.X - Polynomial.C (α k))) (n : ℕ) :
    rLucasPolynomial r s x y n
      = ∑ k, α k ^ n * ((s + 1) * α k - s * x) / ((r + 1) * α k - r * x) := by
  rw [rLucasPolynomial_eq_fibonacci_difference hr,
    fibonacci_binet_all hr x y α hα hP (n + 1), fibonacci_binet_all hr x y α hα hP n,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

end MetaMathlibExt
