/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Trinomial coefficients as coefficients of a rational series

For natural numbers `n` and `k`, Otmani's coefficient formula extracts the trinomial
coefficient in row `n` and column `k` from a rational formal power series over `ℚ`.
Both coefficient arrays satisfy the same three-term row recurrence. At columns `0` and `1`,
the missing terms on the series side are polynomials of degree less than the extraction index.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, pp. 1–29, Theorem 3, pp. 5–6.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.html>
-/

open PowerSeries

namespace MetaMathlibExt

private theorem trinomialCoefficient_succ_row (n k : ℕ) :
    trinomialCoefficient (n + 1) k = trinomialCoefficient n k +
      (if 1 ≤ k then trinomialCoefficient n (k - 1) else 0) +
      (if 2 ≤ k then trinomialCoefficient n (k - 2) else 0) := by
  let p : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  change (p ^ (n + 1)).coeff k = _
  have hshift : (Polynomial.X * p ^ n).coeff k =
      if 1 ≤ k then (p ^ n).coeff (k - 1) else 0 := by
    simpa only [pow_one] using Polynomial.coeff_X_pow_mul' (p ^ n) 1 k
  rw [pow_succ', show p * p ^ n = p ^ n + Polynomial.X * p ^ n + Polynomial.X ^ 2 * p ^ n by
    dsimp only [p]
    ring]
  simp only [Polynomial.coeff_add, hshift, Polynomial.coeff_X_pow_mul', trinomialCoefficient, p]

/-- **Trinomial coefficients as coefficients of a rational series.** Write $\binom{n}{k}_2$ for
the trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and $[t^m]\,F$ for the
coefficient of $t^m$ in a formal power series $F$ over $\mathbb{Q}$. For all natural numbers
$n$ and $k$, $\binom{n}{k}_2 = [t^{2n}]\,(1 - t + t^2)^n (1 - t)^{-1} \left(t/(1-t)\right)^k$.

The paper also allows negative integers $k$; that case is not included here.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 3 (`jis-2025-25.3.5-thm-3`). -/
public theorem trinomialCoefficient_eq_coeff (n k : ℕ) :
    (trinomialCoefficient n k : ℚ) =
      coeff (2 * n) ((1 - X + X ^ 2) ^ n * (1 - X)⁻¹ * (X * (1 - X)⁻¹) ^ k) := by
  let A : PowerSeries ℚ := 1 - X
  let Y : PowerSeries ℚ := X * A⁻¹
  let q : Polynomial ℚ := 1 - Polynomial.X + Polynomial.X ^ 2
  let Q : PowerSeries ℚ := q
  let F (n k : ℕ) := Q ^ n * A⁻¹ * Y ^ k
  have hA0 : constantCoeff A = 1 := by simp [A]
  have hA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by simp [hA0])
  have hAY : A * Y = X := by
    rw [show A * Y = (A * A⁻¹) * X by simp only [Y]; ac_rfl, hA, one_mul]
  have hQform : Q = 1 - X + X ^ 2 := by simp [Q, q]
  have hQ : Q = A ^ 2 + A * X + X ^ 2 := by
    rw [hQform]
    dsimp only [A]
    ring
  have hQ₀ : Q * A⁻¹ = 1 + X ^ 2 * A⁻¹ := by
    calc
      _ = (A + X) * (A * A⁻¹) + X ^ 2 * A⁻¹ := by rw [hQ]; ring
      _ = _ := by rw [hA]; simp [A]
  have hQ₁ : Q * A⁻¹ * Y = X + X ^ 2 * (A⁻¹ * Y + A⁻¹) := by
    calc
      _ = (A * Y) * (A * A⁻¹) + X * (A * Y) * A⁻¹ + X ^ 2 * A⁻¹ * Y := by
        rw [hQ]
        ring
      _ = _ := by rw [hAY, hA]; ring
  have hQ₂ : Q * Y ^ 2 = X ^ 2 * (Y ^ 2 + Y + 1) := by
    calc
      _ = (A * Y) ^ 2 + (A * Y) * X * Y + X ^ 2 * Y ^ 2 := by rw [hQ]; ring
      _ = _ := by rw [hAY]; ring
  have hdeg : q.natDegree ≤ 2 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_sub_le (1 : Polynomial ℚ) Polynomial.X).trans (by simp)
    · simp
  have hvanish (n j : ℕ) (hj : j < 2) : coeff (2 * n + 2) (Q ^ n * X ^ j) = 0 := by
    rw [show Q ^ n * X ^ j = ((q ^ n * Polynomial.X ^ j : Polynomial ℚ) : PowerSeries ℚ) by
      simp [Q], Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc
      _ ≤ n * 2 + j :=
        Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le n hdeg)
          (Polynomial.natDegree_X_pow_le j)
      _ < _ := by omega
  rw [← hQform]
  change (trinomialCoefficient n k : ℚ) = coeff (2 * n) (F n k)
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [F, hA0, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
        trinomialCoefficient_zero_zero]
    | succ k => simp [F, Y, pow_succ, coeff_zero_eq_constantCoeff_apply, trinomialCoefficient,
        Polynomial.coeff_one]
  | succ n ih =>
    have hshift (f : PowerSeries ℚ) : coeff (2 * (n + 1)) (X ^ 2 * f) = coeff (2 * n) f := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, coeff_X_pow_mul]
    cases k with
    | zero =>
      have hstep : F (n + 1) 0 = Q ^ n + X ^ 2 * F n 0 := by
        simp only [F, pow_succ Q n, pow_zero, mul_one]
        calc
          _ = Q ^ n * (Q * A⁻¹) := by ac_rfl
          _ = _ := by rw [hQ₀]; ring
      have hz : coeff (2 * (n + 1)) (Q ^ n) = 0 := by
        simpa [Nat.mul_succ] using hvanish n 0 (by decide)
      simp [trinomialCoefficient_succ_row n 0, hstep, hshift, hz, ih]
    | succ k =>
      cases k with
      | zero =>
        have hstep : F (n + 1) 1 = Q ^ n * X + X ^ 2 * (F n 1 + F n 0) := by
          simp only [F, pow_succ Q n, pow_one, pow_zero, mul_one]
          calc
            _ = Q ^ n * (Q * A⁻¹ * Y) := by ac_rfl
            _ = _ := by rw [hQ₁]; ring
        have hz : coeff (2 * (n + 1)) (Q ^ n * X) = 0 := by
          simpa [Nat.mul_succ] using hvanish n 1 (by decide)
        simp [trinomialCoefficient_succ_row n 1, hstep, hshift, hz, ih]
      | succ k =>
        have hstep : F (n + 1) (k + 2) = X ^ 2 * (F n (k + 2) + F n (k + 1) + F n k) := by
          calc
            _ = Q ^ n * A⁻¹ * Y ^ k * (Q * Y ^ 2) := by
              simp only [F, pow_succ Q n, pow_add Y k 2]
              ac_rfl
            _ = _ := by
              rw [hQ₂]
              simp only [F, pow_add Y k 2, pow_succ Y k]
              ring
        change (trinomialCoefficient (n + 1) (k + 2) : ℚ) = coeff (2 * (n + 1)) (F (n + 1) (k + 2))
        rw [trinomialCoefficient_succ_row, hstep, hshift]
        simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
          show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, Nat.cast_add, map_add, ih]

end MetaMathlibExt
