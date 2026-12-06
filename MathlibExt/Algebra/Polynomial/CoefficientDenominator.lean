/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Lemmas

/-!
# Denominators of rational polynomials

`polynomialDenominator P` is the least common multiple of the denominators of the coefficients
of `P : ℚ[X]`; it is `1` exactly when `P` has integer coefficients.

## Main definitions

* `MetaMathlibExt.polynomialDenominator`

## Main statements

* `MetaMathlibExt.coeff_den_dvd_polynomialDenominator`
* `MetaMathlibExt.polynomialDenominator_eq_one_iff`
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

/-- **Denominator of a rational polynomial.** For a polynomial $P \in \mathbb{Q}[x]$, the
denominator $\operatorname{denom}(P)$ is the least common multiple of the denominators (in lowest
terms) of the nonzero coefficients of $P$; in particular $\operatorname{denom}(0) = 1$. Thus
$\operatorname{denom}(P) = 1$ exactly when $P \in \mathbb{Z}[x]$.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Section 2 (notation
`denom`). -/
public def polynomialDenominator (P : ℚ[X]) : ℕ :=
  P.support.lcm fun i => (P.coeff i).den

/- Defining equation for the polynomial denominator. -/
public theorem polynomialDenominator_eq_lcm_support (P : ℚ[X]) :
    polynomialDenominator P = P.support.lcm (fun i => (P.coeff i).den) := rfl

/-- **Coefficient denominators divide the denominator of a polynomial.** For every polynomial
$P \in \mathbb{Q}[x]$ and every $i \in \mathbb{N}$, the denominator (in lowest terms) of the
coefficient of $x^i$ in $P$ divides the denominator $\operatorname{denom}(P)$ of $P$.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Section 2
(definition of `denom`). -/
public theorem coeff_den_dvd_polynomialDenominator (P : ℚ[X]) (i : ℕ) :
    (P.coeff i).den ∣ polynomialDenominator P := by
  by_cases hi : i ∈ P.support
  · exact Finset.dvd_lcm hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

/-- **Divisibility by a polynomial denominator.** A natural number is divisible by the
least common denominator of a rational polynomial exactly when it is divisible by every
coefficient denominator. -/
public theorem polynomialDenominator_dvd_iff {P : ℚ[X]} {u : ℕ} :
    polynomialDenominator P ∣ u ↔ ∀ i, (P.coeff i).den ∣ u :=
  ⟨fun h i => (coeff_den_dvd_polynomialDenominator P i).trans h,
    fun h => Finset.lcm_dvd fun i _ => h i⟩

/-- **Denominator after natural scaling.** For every $P \in \mathbb{Q}[x]$ and $a \in \mathbb{N}$,
$\operatorname{denom}(aP) = \operatorname{denom}(P)/\gcd(\operatorname{denom}(P), a)$. -/
public theorem polynomialDenominator_natCast_mul (P : ℚ[X]) (a : ℕ) :
    polynomialDenominator ((a : ℚ[X]) * P) =
      polynomialDenominator P / Nat.gcd (polynomialDenominator P) a := by
  have clear (m u : ℕ) (hm : 0 < m) : m / Nat.gcd m a ∣ u ↔ m ∣ a * u := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m a) (Nat.gcd_pos_of_pos_left a hm)]
    exact dvd_gcd_mul_iff_dvd_mul
  have coeffDen (q : ℚ) : ((a : ℚ) * q).den = q.den / Nat.gcd q.den a := by
    rw [Rat.mul_den, Rat.den_natCast, one_mul, Rat.num_natCast, Int.natAbs_mul,
      Int.natAbs_natCast, Nat.gcd_comm (a * q.num.natAbs),
      q.reduced.gcd_mul_right_cancel_right]
  have hP : 0 < polynomialDenominator P :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (P.coeff i).den_pos.ne')
  have h (u : ℕ) : polynomialDenominator ((a : ℚ[X]) * P) ∣ u ↔
      polynomialDenominator P / Nat.gcd (polynomialDenominator P) a ∣ u := by
    have hcoeff (i : ℕ) := clear (P.coeff i).den u (P.coeff i).den_pos
    rw [clear _ _ hP, polynomialDenominator_dvd_iff, polynomialDenominator_dvd_iff]
    simp only [coeff_natCast_mul, coeffDen, hcoeff]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- **Denominator one characterizes integer polynomials.** For every polynomial
$P \in \mathbb{Q}[x]$, its denominator $\operatorname{denom}(P)$ equals $1$ if and only if, for
every $i \in \mathbb{N}$, the coefficient of $x^i$ in $P$ is an integer.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Section 1
(`denom(B_n(x)) > 1` is equivalent to `B_n(x) ∉ ℤ[x]`). -/
public theorem polynomialDenominator_eq_one_iff (P : ℚ[X]) :
    polynomialDenominator P = 1 ↔ ∀ i, (P.coeff i).den = 1 := by
  constructor
  · intro h i
    exact Nat.dvd_one.mp (h ▸ coeff_den_dvd_polynomialDenominator P i)
  · intro h
    exact Nat.dvd_one.mp (Finset.lcm_dvd fun i _ => (h i).symm ▸ dvd_refl 1)

end MetaMathlibExt
