/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.NumberTheory.RFibonacciPolynomialSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Binet formula for the r-Fibonacci polynomials

For `1 ≤ r`, if the characteristic polynomial `X^(r+1) - x * X^r - y` splits over a field
into pairwise distinct linear factors, its roots give a formula for every term `U_(n+1)`.
Lagrange interpolation gives the initial moments and the root equation gives their recurrence.
This argument works in arbitrary characteristic and allows a simple zero root.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Theorem 1(i), pp. 3–4 (the r-Fibonacci formula). The paper cites L. Cerlienco, M. Mignotte
  and F. Piras, *Suites récurrentes linéaires, propriétés algébriques et arithmétiques*,
  L'Enseignement Mathématique (2) 33 (1987), pp. 67–108, for the power-sum representation.
* The moment recurrence follows the method of `rootMoment_recurrence` in
  `MathlibExt.NumberTheory.RFibonacciPolynomialNegRFibonacciEqSumRoots`, for a different
  characteristic polynomial. The proof uses Mathlib's `Lagrange.coeff_eq_sum` in place of
  the paper's Vandermonde determinant calculation.
-/

namespace MetaMathlibExt

open Polynomial

/-- **Binet formula for the $r$-Fibonacci polynomials (distinct zeros).** Let $K$ be a field, let
$r \ge 1$ be a natural number and let $x, y \in K$. Suppose that
$t^{r+1} - x t^r - y = \prod_{k=0}^{r} (t - \alpha_k)$ in $K[t]$, where
$\alpha_0, \dots, \alpha_r \in K$ are pairwise distinct. Then for every $n \ge 0$ the
$r$-Fibonacci polynomials $U^{(r)}_n(x, y)$ satisfy
$$U^{(r)}_{n+1}(x, y) = \sum_{k=0}^{r} \frac{\alpha_k^{n+1}}{(r+1) \alpha_k - r x}.$$

The paper's hypothesis $y \ne -\frac{1}{r} \left( \frac{rx}{r+1} \right)^{r+1}$ is replaced by the
distinctness of the zeros it is meant to guarantee (it does not exclude the multiple zero $0$
when $y = 0$, $r \ge 2$).

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
public theorem rFibonacciPolynomial_eq_sum_roots {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = ∏ k, (Polynomial.X - Polynomial.C (α k))) (n : ℕ) :
    rFibonacciPolynomial r x y (n + 1)
      = ∑ k, α k ^ (n + 1) / ((r + 1) * α k - r * x) := by
  classical
  have hnodal : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = Lagrange.nodal Finset.univ α := hP
  let d (k : Fin (r + 1)) : K := ∏ j ∈ Finset.univ.erase k, (α k - α j)
  let moment (m : ℕ) : K := ∑ k, α k ^ m / d k
  have hroot (k : Fin (r + 1)) : α k ^ (r + 1) = x * α k ^ r + y := by
    have h := Lagrange.eval_nodal_at_node (s := Finset.univ) (v := α) (Finset.mem_univ k)
    rw [← hnodal] at h
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h
    have h' : α k ^ (r + 1) - x * α k ^ r = y := sub_eq_zero.mp h
    rw [sub_eq_iff_eq_add] at h'
    exact h'.trans (add_comm _ _)
  have hmoment (m : ℕ) : moment (m + (r + 1)) = x * moment (m + r) + y * moment m := by
    simp only [moment, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add (α k) m (r + 1), pow_add (α k) m r, hroot k]
    ring
  -- Using a truncated index includes the zero moments below degree `r`.
  have hmatch (j : ℕ) : moment j = rFibonacciPolynomial r x y (j + 1 - r) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j ≤ r
      · have hcoeff := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn
          (P := (X : K[X]) ^ j) (by
            simpa only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
              WithBot.coe_lt_coe] using Nat.lt_succ_of_le hj)
        have hm : moment j = ((X : K[X]) ^ j).coeff r := by
          simpa only [moment, d, eval_pow, eval_X, Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel] using hcoeff.symm
        rw [hm, coeff_X_pow]
        by_cases he : r = j
        · subst j
          rw [show r + 1 - r = 0 + 1 by omega, rFibonacciPolynomial_succ_of_lt x y (by omega)]
          simp
        · rw [show j + 1 - r = 0 by omega, rFibonacciPolynomial_zero, ite_eq_right he]
      · let m := j - (r + 1)
        have hj' : j = m + (r + 1) := by omega
        rw [hj', hmoment, ih (m + r) (by omega), ih m (by omega)]
        rw [show m + r + 1 - r = m + 1 by omega,
          show m + (r + 1) + 1 - r = (m + 1) + 1 by omega]
        by_cases h : m + 1 < r
        · rw [rFibonacciPolynomial_succ_of_lt x y h,
            rFibonacciPolynomial_succ_of_lt x y (by omega : m < r),
            show m + 1 - r = 0 by omega, rFibonacciPolynomial_zero, mul_zero, add_zero, pow_succ']
        · rw [rFibonacciPolynomial_succ_of_le x y (Nat.le_of_not_gt h)]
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
  calc
    rFibonacciPolynomial r x y (n + 1) = moment (n + r) := by
      simpa only [show n + r + 1 - r = n + 1 by omega] using (hmatch (n + r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hweight]
      by_cases hk : α k = 0
      · rw [hk, zero_pow (by omega : n + r ≠ 0), zero_pow (Nat.succ_ne_zero n)]
        simp only [zero_div]
      · rw [show n + r = (r - 1) + (n + 1) by omega, pow_add,
          mul_div_mul_left _ _ (pow_ne_zero _ hk)]

end MetaMathlibExt
