/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
public import MathlibExt.Algebra.Polynomial.ChebyshevCPartialSumTopCoeffs

/-!
# Chebyshev approximation to the Kassel–Reutenauer polynomials

For $n \ge 2$, the degree of $\bar P_n - F_{n-1}$ is strictly less than $n/2 - 1$.
The Chebyshev coefficients agree in the top range, and the remaining terms are too low
in degree to contribute there in the monomial basis. For $n \ge 10$, this also gives the six
leading coefficients of $\bar P_n$ from those of $F_{n-1}$.

## References

* Christian Kassel and Christophe Reutenauer, *Pairs of Intertwined Integer Sequences*,
  Journal of Integer Sequences 29 (2026), Article 26.4.4, pp. 1–25, Theorem 12 (§4.1),
  Corollaries 10 (p. 12) and 13 (p. 13), and Lemma 14.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kassel/kas20.pdf
* Christian Kassel and Christophe Reutenauer, *Complete determination of the zeta function of the
  Hilbert scheme of n points on a two-dimensional torus*, The Ramanujan Journal 46 (2018),
  pp. 633–655, Theorem 1.3 (the divisor-count formula behind Lemma 14).
-/

open Polynomial

namespace MetaMathlibExt

private theorem natDegree_chebyshevC_le (i : ℕ) : (Chebyshev.C ℤ i).natDegree ≤ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i hi hi' =>
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.C_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hi.trans (by omega)))
    have hmul := natDegree_mul_le (p := (X : ℤ[X])) (q := Chebyshev.C ℤ ((i : ℤ) + 1))
    rw [natDegree_X] at hmul
    have hi'Cast : (Chebyshev.C ℤ ((i : ℤ) + 1)).natDegree ≤ i + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi'
    exact hmul.trans (by omega)

/-- **Approximation of $\bar P_n$ by $F_{n-1}$.** Let $\bar P_n$ be the Kassel–Reutenauer
polynomials, and for $r \ge 0$ let $F_r(X) = 1 + \sum_{j=1}^{r} \bar T_j(X)$ be the partial sum
of the monic Chebyshev polynomials $\bar T_j$. For $n \ge 2$, every nonzero coefficient of
$\bar P_n(X) - F_{n-1}(X)$ sits in a degree $k$ with $2k + 2 < n$; that is, the difference has
degree less than $n/2 - 1$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Theorem 12 (§4.1)
(`jis-2026-26.4.4-thm-12`). -/
public theorem kasselReutenauerPoly_sub_chebyshevCPartialSum_coeff (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (hk : (kasselReutenauerPoly n - chebyshevCPartialSum (n - 1)).coeff k ≠ 0) :
    2 * k + 2 < n := by
  by_contra h
  apply hk
  rw [coeff_sub, coeff_kasselReutenauerPoly, coeff_chebyshevCPartialSum, sub_eq_zero]
  congr 1
  · by_cases hz : k = 0
    · have ha := kasselReutenauerCoeff_eq_one n 0 (by omega) (by omega) (by omega)
      simp [hz, ha]
    · simp [hz]
  · refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hik : i < k
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_chebyshevC_le i).trans_lt hik), mul_zero]
    · rw [kasselReutenauerCoeff_eq_one n i (by omega) (by omega) (Finset.mem_Icc.mp hi).2,
        Nat.cast_one, one_mul]

/-- **Top coefficients of the Kassel–Reutenauer polynomials.** For $n \ge 10$, the polynomial
$$
\bar P_n(X) - \Bigl(X^{n-1} + X^{n-2} - (n-2) X^{n-3} - (n-3) X^{n-4} +
\tbinom{n-3}{2} X^{n-5} + \tbinom{n-4}{2} X^{n-6}\Bigr)
$$
has degree less than $n - 6$, where $\bar P_n$ is the Kassel–Reutenauer polynomial. That is, up
to terms of degree at most $n - 7$, $\bar P_n(X)$ equals
$X^{n-1} + X^{n-2} - (n-2) X^{n-3} - (n-3) X^{n-4} + \frac{(n-3)(n-4)}{2} X^{n-5} +
\frac{(n-4)(n-5)}{2} X^{n-6}$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Corollary 13 (p. 13)
(`jis-2026-26.4.4-cor-13`). -/
public theorem kasselReutenauerPoly_top_coeffs (n : ℕ) (hn : 10 ≤ n) :
    (kasselReutenauerPoly n -
        (X ^ (n - 1) + X ^ (n - 2) - ((n - 2 : ℕ) : ℤ[X]) * X ^ (n - 3) -
          ((n - 3 : ℕ) : ℤ[X]) * X ^ (n - 4) + ((n - 3).choose 2 : ℤ[X]) * X ^ (n - 5) +
          ((n - 4).choose 2 : ℤ[X]) * X ^ (n - 6))).degree <
      ((n - 6 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have hagree : (kasselReutenauerPoly n - chebyshevCPartialSum (n - 1)).coeff k = 0 := by
    by_contra h
    have := kasselReutenauerPoly_sub_chebyshevCPartialSum_coeff n (by omega) k h
    omega
  rw [coeff_sub, sub_eq_zero] at hagree ⊢
  rw [hagree, ← sub_eq_zero, ← coeff_sub]
  have h := (degree_lt_iff_coeff_zero _ _).mp
    (chebyshevCPartialSum_top_coeffs (n - 1) (by omega)) k (by omega)
  simpa only [Nat.sub_sub, Nat.reduceAdd] using h

end MetaMathlibExt
