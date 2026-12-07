/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.NegRFibonacciPolynomial
import Mathlib.Tactic.Ring

/-!
# Generating functions of the negative-order Fibonacci and Lucas polynomials

For $r \ge 2$, an element $x$ of a commutative ring and a unit $y$, these identities give
formal generating functions. The paper gives the functions in quotient form with a complex
series variable; here the denominator is cleared and no convergence hypothesis is needed.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Definition 4 (p. 16) and Theorem 8 (pp. 17–18).
* In `MathlibExt.NumberTheory.NegRFibonacciGeneratingFunction`,
  `negRFibonacci_generatingFunction` supplies the coefficient-comparison method used for
  the companion sequence.
-/

namespace MetaMathlibExt

/-- Let $A$ be a commutative ring, $r \ge 1$, $x \in A$, $y$ a unit of $A$ and
$D = 1 - y^{-1} z^r + x y^{-1} z^{r+1}$. If $f : ℕ → A$ vanishes at every
$n$ with $0 < n < r$ and satisfies $f_{n+1} = y^{-1} f_{n-r+1} - y^{-1} x f_{n-r}$ for all
$n \ge r$, then $D \sum_{n \ge 0} f_n z^n = f_0 + (f_r - y^{-1} f_0) z^r$. -/
private theorem denom_mul_mk_eq_initial_terms {A : Type*} [CommRing A] {r : ℕ} (hr : 1 ≤ r)
    (x : A) (y : Aˣ) (f : ℕ → A) (hf0 : ∀ n, n + 1 < r → f (n + 1) = 0)
    (hf : ∀ n, r ≤ n → f (n + 1) = ↑y⁻¹ * f (n - r + 1) - ↑y⁻¹ * x * f (n - r)) :
    (1 - PowerSeries.C (↑y⁻¹ : A) * PowerSeries.X ^ r
        + PowerSeries.C (x * ↑y⁻¹) * PowerSeries.X ^ (r + 1)) * PowerSeries.mk f
      = PowerSeries.C (f 0) + PowerSeries.C (f r - ↑y⁻¹ * f 0) * PowerSeries.X ^ r := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul_X_pow]
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_C]
  cases n with
  | zero => simp [show 0 ≠ r by omega, show ¬r ≤ 0 by omega]
  | succ m =>
    rcases lt_trichotomy (m + 1) r with h | h | h
    · simp [show ¬r ≤ m + 1 by omega, show ¬r ≤ m by omega, h.ne, hf0 m h]
    · simp [← h]
    · simp [hf m (by omega), show r ≤ m + 1 by omega, show r ≤ m by omega, h.ne',
        show m + 1 - r = m - r + 1 by omega]
      ring

/-- **Generating function of the (-r)-Fibonacci polynomials.** Let $A$ be a commutative ring,
$r \ge 2$, $x \in A$ and $y$ a unit of $A$, and write $U_n = U^{(-r)}_n(x, y)$. In the ring
$A[[z]]$ of formal power series,
$$\left(1 - y^{-1} z^r + x y^{-1} z^{r+1}\right) \sum_{n \ge 0} U_{n+1} z^n = 1.$$

The paper states the identity for complex $z$; convergence is not part of this statement.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 8 (`integers-2025-A38-thm-8`). -/
public theorem negRFibonacci_generatingFunction {A : Type*} [CommRing A] {r : ℕ}
    (hr : 2 ≤ r) (x : A) (y : Aˣ) :
    (1 - PowerSeries.C (↑y⁻¹ : A) * PowerSeries.X ^ r
        + PowerSeries.C (x * ↑y⁻¹) * PowerSeries.X ^ (r + 1)) *
      PowerSeries.mk (fun n => negRFibonacci r x y (n + 1)) = 1 := by
  rw [denom_mul_mk_eq_initial_terms (by omega) x y (fun n => negRFibonacci r x y (n + 1))
    (fun n h => negRFibonacci_succ_of_lt (n := n + 1) x y n.succ_pos h) fun n hn => by
      rw [negRFibonacci_succ_of_le x y (by omega) (show r ≤ n + 1 by omega),
        show n + 1 - r = n - r + 1 by omega]]
  simp [negRFibonacci_one, negRFibonacci_succ_of_le (n := r) x y (by omega) le_rfl,
    negRFibonacci_zero]

/-- **Generating function of the companion sequence $V^{(-r)}$.** Let $A$ be a commutative
ring, $r \ge 2$ a natural number, $x \in A$ and $y$ a unit of $A$, and let $V^{(-r)}_n(x, y)$
be the companion sequence of the $(-r)$-Fibonacci polynomials. In the ring $A[[z]]$ of formal
power series,

$$(1 - y^{-1} z^r + x y^{-1} z^{r+1}) \sum_{n \ge 0} V^{(-r)}_n(x, y) z^n = r + 1 - y^{-1} z^r.$$

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 8 (`integers-2025-A38-thm-8`). -/
public theorem negRLucas_generatingFunction {A : Type*} [CommRing A] {r : ℕ}
    (hr : 2 ≤ r) (x : A) (y : Aˣ) :
    (1 - PowerSeries.C (↑y⁻¹ : A) * PowerSeries.X ^ r
        + PowerSeries.C (x * ↑y⁻¹) * PowerSeries.X ^ (r + 1)) *
      PowerSeries.mk (fun n => negRLucas r x y n)
      = PowerSeries.C ((r : A) + 1) - PowerSeries.C (↑y⁻¹ : A) * PowerSeries.X ^ r := by
  have hr' : 1 ≤ r := by omega
  rw [denom_mul_mk_eq_initial_terms hr' x y (negRLucas r x y)
    (fun n h => negRLucas_succ_of_lt x y h)
    fun n hn => negRLucas_succ_of_le x y hr' hn, negRLucas_zero, negRLucas_self x y hr',
    show (r : A) * ↑y⁻¹ - ↑y⁻¹ * (r + 1) = -↑y⁻¹ by ring, map_neg, neg_mul, ← sub_eq_add_neg]

end MetaMathlibExt
