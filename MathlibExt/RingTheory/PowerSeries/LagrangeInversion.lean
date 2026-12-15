/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Lagrange inversion for formal power series

Let `R` be a commutative `ℚ`-algebra, `Φ` a power series over `R` and `A` a power series with
constant coefficient `0` satisfying `A = X · Φ(A)`, where `Φ(A)` is the substitution
`PowerSeries.subst A Φ`. Lagrange's inversion theorem gives the coefficients of the powers of `A`
and of every power series `H(A)`:

$$N\,[y^N]\,A^m = m\,[u^{N-m}]\,\Phi^N, \qquad N\,[y^N]\,H(A) = [u^{N-1}]\,H'(u)\,\Phi(u)^N.$$

The proof is a strong induction on `N`: $A^m = X^m\,\Phi(A)^m$ expresses $[y^N]A^m$ through the
coefficients $[y^{N-m}]A^j$, and the derivative identity
$\sum_j j\,[u^j]\Phi^m\,[u^{M-j}]\Phi^M = [u^{M-1}]\,(\Phi^m)'\,\Phi^M$ closes the induction.

## Main results

* `coeff_pow_mul_eq`: $N\,[y^N]A^m = m\,[u^{N-m}]\Phi^N$ for $1 \le m \le N$.
* `coeff_subst_mul_eq`: $N\,[y^N]H(A) = [u^{N-1}]\,H'\,\Phi^N$ for $N \ge 1$.

The theorem is stated in the source for power series over $\mathbb{C}$ with $\Phi(0) \ne 0$; the
statements here, over every commutative `ℚ`-algebra and for every `Φ`, and their proof are derived
here.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  Appendix A.6, Theorem A.2, p. 732, equations (13) and (14).
-/

@[expose] public section

namespace PowerSeries.LagrangeInversion

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- **Powers of a series without constant term.** If $A(0) = 0$ then $[y^M]A^j = 0$ for
$M < j$. -/
theorem coeff_pow_eq_zero_of_lt {A : R⟦X⟧} (hA : constantCoeff A = 0) {M j : ℕ} (h : M < j) :
    coeff M (A ^ j) = 0 := by
  obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hA
  rw [mul_pow, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

omit [Algebra ℚ R] in
/-- **Coefficients of a substitution as a finite sum.** If $A(0) = 0$ then
$[y^M]f(A) = \sum_{j \le M} [u^j]f \cdot [y^M]A^j$. -/
theorem coeff_subst_eq_sum {A : R⟦X⟧} (hA : constantCoeff A = 0) (f : R⟦X⟧) (M : ℕ) :
    coeff M (subst A f) = ∑ j ∈ Finset.range (M + 1), coeff j f * coeff M (A ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hA)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1))]
  · simp [smul_eq_mul]
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hj
    rw [coeff_pow_eq_zero_of_lt hA (by omega), smul_zero]

omit [Algebra ℚ R] in
/-- **The derivative identity of Lagrange inversion.** For $M \ge 1$,
$\sum_{j \le M} [u^j]F \cdot j \cdot [u^{M-j}]G = [u^{M-1}]\,F'\,G$. -/
theorem sum_coeff_mul_eq_coeff_derivative_mul (F G : R⟦X⟧) {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range (M + 1), coeff j F * (j : R) * coeff (M - j) G =
      coeff (M - 1) (d⁄dX F * G) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, coeff_derivative]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show M + 1 - (j + 1) = M - j by omega]
  push_cast
  ring

variable {Φ A : R⟦X⟧}

omit [Algebra ℚ R] in
/-- **The power recurrence.** If $A = X\,\Phi(A)$ with $A(0) = 0$, then for $m \le N$,
$[y^N]A^m = \sum_{j \le N - m} [u^j]\Phi^m \cdot [y^{N-m}]A^j$. -/
theorem coeff_pow_eq_sum (hA0 : constantCoeff A = 0) (hA : A = X * subst A Φ) {N m : ℕ}
    (hmN : m ≤ N) :
    coeff N (A ^ m) = ∑ j ∈ Finset.range (N - m + 1), coeff j (Φ ^ m) * coeff (N - m) (A ^ j) := by
  have hpow : A ^ m = X ^ m * subst A (Φ ^ m) := by
    conv_lhs => rw [hA]
    rw [mul_pow, subst_pow (HasSubst.of_constantCoeff_zero' hA0)]
  rw [hpow, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h' => absurd hmN h'), coeff_subst_eq_sum hA0]

/-- **Lagrange inversion for powers.** Let `R` be a commutative `ℚ`-algebra, `Φ : R⟦X⟧` and
`A : R⟦X⟧` with constant coefficient `0` and $A = X\,\Phi(A)$ (the substitution
`PowerSeries.subst A Φ`). Then for all $1 \le m \le N$,
$$N\,[y^N]\,A^m = m\,[u^{N-m}]\,\Phi^N.$$

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
Appendix A.6, Theorem A.2, p. 732, equation (13), stated there over $\mathbb{C}$ for
$\Phi(0) \ne 0$; the statement over a commutative `ℚ`-algebra and for every `Φ` is derived here. -/
theorem coeff_pow_mul_eq (hA0 : constantCoeff A = 0) (hA : A = X * subst A Φ) :
    ∀ N m : ℕ, 1 ≤ m → m ≤ N → (N : R) * coeff N (A ^ m) = m * coeff (N - m) (Φ ^ N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m hm hmN
  rw [coeff_pow_eq_sum hA0 hA hmN]
  set M := N - m with hMdef
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have hNm : N = m := by omega
    subst hNm
    rw [hM]
    simp
  · -- multiply by `M`, use the induction hypothesis and the derivative identity
    have hMu : IsUnit (M : R) := by
      have : (M : R) = algebraMap ℚ R (M : ℚ) := by simp
      rw [this]
      exact (IsUnit.mk0 (M : ℚ) (by exact_mod_cast hM.ne')).map _
    apply hMu.mul_left_cancel
    have hsum : (M : R) * ∑ j ∈ Finset.range (M + 1), coeff j (Φ ^ m) * coeff M (A ^ j) =
        ∑ j ∈ Finset.range (M + 1), coeff j (Φ ^ m) * (j : R) * coeff (M - j) (Φ ^ M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simp [coeff_one, hM.ne']
      · rw [mul_left_comm, ih M (by omega) j hj0 (by omega)]
        ring
    have hder : (N : R⟦X⟧) * d⁄dX (Φ ^ m) * Φ ^ M = (m : R⟦X⟧) * d⁄dX (Φ ^ N) := by
      rw [derivative_pow, derivative_pow]
      have h1 : Φ ^ (m - 1) * Φ ^ M = Φ ^ (N - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc (N : R⟦X⟧) * ((m : R⟦X⟧) * Φ ^ (m - 1) * d⁄dX Φ) * Φ ^ M
          = (m : R⟦X⟧) * ((N : R⟦X⟧) * (Φ ^ (m - 1) * Φ ^ M) * d⁄dX Φ) := by ring
        _ = (m : R⟦X⟧) * ((N : R⟦X⟧) * Φ ^ (N - 1) * d⁄dX Φ) := by rw [h1]
    calc (M : R) * ((N : R) * ∑ j ∈ Finset.range (M + 1), coeff j (Φ ^ m) * coeff M (A ^ j))
        = (N : R) * ((M : R) * ∑ j ∈ Finset.range (M + 1),
            coeff j (Φ ^ m) * coeff M (A ^ j)) := by ring
      _ = (N : R) * coeff (M - 1) (d⁄dX (Φ ^ m) * Φ ^ M) := by
          rw [hsum, sum_coeff_mul_eq_coeff_derivative_mul _ _ hM]
      _ = coeff (M - 1) ((N : R⟦X⟧) * d⁄dX (Φ ^ m) * Φ ^ M) := by
          rw [mul_assoc, ← map_natCast (C (R := R)) N, coeff_C_mul]
      _ = coeff (M - 1) ((m : R⟦X⟧) * d⁄dX (Φ ^ N)) := by rw [hder]
      _ = (M : R) * ((m : R) * coeff M (Φ ^ N)) := by
          rw [← map_natCast (C (R := R)) m, coeff_C_mul, coeff_derivative,
            Nat.sub_add_cancel hM]
          push_cast [Nat.cast_sub hM]
          ring

/-- **Lagrange–Bürmann inversion.** Let `R` be a commutative `ℚ`-algebra, `Φ : R⟦X⟧` and
`A : R⟦X⟧` with constant coefficient `0` and $A = X\,\Phi(A)$. Then for every power series `H`
and every $N \ge 1$,
$$N\,[y^N]\,H(A) = [u^{N-1}]\,H'(u)\,\Phi(u)^N.$$

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
Appendix A.6, Theorem A.2, p. 732, equation (14), stated there over $\mathbb{C}$ for
$\Phi(0) \ne 0$; the statement over a commutative `ℚ`-algebra and for every `Φ` is derived here. -/
theorem coeff_subst_mul_eq (hA0 : constantCoeff A = 0) (hA : A = X * subst A Φ) (H : R⟦X⟧)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : R) * coeff N (subst A H) = coeff (N - 1) (d⁄dX H * Φ ^ N) := by
  rw [coeff_subst_eq_sum hA0, ← sum_coeff_mul_eq_coeff_derivative_mul _ _ hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    simp [coeff_one, show N ≠ 0 by omega]
  · rw [mul_left_comm, coeff_pow_mul_eq hA0 hA N j hj0 (by omega)]
    ring

end PowerSeries.LagrangeInversion
