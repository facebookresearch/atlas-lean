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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trinomial coefficients as coefficients of a rational series

For natural numbers `n` and `k`, Otmani's coefficient formula extracts the trinomial
coefficient in row `n` and column `k` from a rational formal power series over `ℚ`.
Both coefficient arrays satisfy the same three-term row recurrence. At columns `0` and `1`,
the missing terms on the series side are polynomials of degree less than the extraction index.

The algebraic Riordan formula uses the even coefficients of its column generating series.
After simplifying the two radical expressions, the symmetrized columns satisfy the same
row recurrence, including the two boundary columns.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, pp. 1–29, Theorems 3 and 6, pp. 5–7.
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

namespace TrinomialRiordan

private theorem cancel_unit {p q u : PowerSeries ℚ} (hu : constantCoeff u ≠ 0)
    (h : p * u = q * u) : p = q := by
  have hi := PowerSeries.mul_inv_cancel u hu
  have e := congrArg (fun a => a * u⁻¹) h
  simpa only [mul_assoc, hi, mul_one] using e

private theorem root_unique {p q : PowerSeries ℚ} (h0 : constantCoeff (p + q) ≠ 0)
    (h : p ^ 2 = q ^ 2) : p = q := by
  apply sub_eq_zero.mp
  apply cancel_unit h0
  linear_combination h

private theorem reflect_constant (f : PowerSeries ℚ) :
    constantCoeff (rescale (-1 : ℚ) f) = constantCoeff f := by
  simpa only [coeff_zero_eq_constantCoeff_apply, pow_zero, one_mul] using
    (coeff_rescale f (-1) 0)

private theorem beta_quadratic (S b : PowerSeries ℚ) (hS : S ^ 2 = 4 - 3 * X ^ 2)
    (h : 2 * (1 - X ^ 2) * b = X * (X + S)) :
    (1 - X ^ 2) * b ^ 2 = X ^ 2 * (b + 1) := by
  let U : PowerSeries ℚ := 1 - X ^ 2
  change 2 * U * b = _ at h
  change U * b ^ 2 = _
  have hU : constantCoeff (4 * U) ≠ 0 := by norm_num [U, map_ofNat]
  apply cancel_unit hU
  calc
    (U * b ^ 2) * (4 * U) = (2 * U * b) ^ 2 := by ring
    _ = (X * (X + S)) ^ 2 := by rw [h]
    _ = X ^ 2 * (X ^ 2 + 2 * X * S + S ^ 2) := by ring
    _ = (X ^ 2 * (b + 1)) * (4 * U) := by
      rw [hS]
      linear_combination -2 * X ^ 2 * h

private theorem column_step (a a' b b' : PowerSeries ℚ)
    (hb : (1 - X ^ 2) * b ^ 2 = X ^ 2 * (b + 1))
    (hb' : (1 - X ^ 2) * b' ^ 2 = X ^ 2 * (b' + 1)) (k : ℕ) :
    let G := fun i => a * b ^ i + a' * b' ^ i
    G (k + 2) = X ^ 2 * (G (k + 2) + G (k + 1) + G k) := by
  dsimp only
  rw [pow_add b k 2, pow_add b' k 2, pow_succ b k, pow_succ b' k]
  linear_combination a * b ^ k * hb + a' * b' ^ k * hb'

private theorem coeff_columns (G : ℕ → PowerSeries ℚ)
    (h0 : G 0 = 2 + X ^ 2 * G 0) (h1 : G 1 = X ^ 2 * (G 1 + G 0))
    (hstep : ∀ k, G (k + 2) = X ^ 2 * (G (k + 2) + G (k + 1) + G k))
    (hconst0 : constantCoeff (G 0) = 2)
    (hconst : ∀ k, constantCoeff (G (k + 1)) = 0) (n k : ℕ) :
    coeff (2 * n) (G k) = 2 * (trinomialCoefficient n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, hconst0, trinomialCoefficient_zero_zero]
    | succ k =>
      simp [coeff_zero_eq_constantCoeff_apply, hconst, trinomialCoefficient, Polynomial.coeff_one]
  | succ n ih =>
    have shift (F : PowerSeries ℚ) : coeff (2 * (n + 1)) (X ^ 2 * F) = coeff (2 * n) F := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, coeff_X_pow_mul]
    cases k with
    | zero =>
      calc
        coeff (2 * (n + 1)) (G 0) = coeff (2 * n) (G 0) := by
          conv_lhs => rw [h0]
          rw [map_add, shift]
          have hpos : 2 * (n + 1) ≠ 0 := by omega
          rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat (C (R := ℚ)) 2).symm,
            coeff_C, ite_eq_right hpos, zero_add]
        _ = _ := by simp [ih, trinomialCoefficient_succ_row]
    | succ k =>
      cases k with
      | zero =>
        calc
          coeff (2 * (n + 1)) (G 1) = coeff (2 * n) (G 1) + coeff (2 * n) (G 0) := by
            conv_lhs => rw [h1]
            rw [shift, map_add]
          _ = _ := by simp [ih, trinomialCoefficient_succ_row, mul_add]
      | succ k =>
        calc
          _ = coeff (2 * n) (G (k + 2)) + coeff (2 * n) (G (k + 1)) + coeff (2 * n) (G k) := by
            conv_lhs => rw [hstep k]
            rw [shift, map_add, map_add]
          _ = _ := by
            rw [trinomialCoefficient_succ_row]
            simp only [show k + 1 + 1 = k + 2 by omega, show 1 ≤ k + 2 by omega,
              show 2 ≤ k + 2 by omega, ite_true, show k + 2 - 1 = k + 1 by omega,
              show k + 2 - 2 = k by omega, Nat.cast_add, ih, mul_add]

private theorem algebraic_columns (S Q : PowerSeries ℚ)
    (hS : S ^ 2 = 4 - 3 * X ^ 2) (hS0 : constantCoeff S = 2)
    (hQ : 2 * Q ^ 2 = 2 - X ^ 2 - X * S) (hQ0 : constantCoeff Q = 1) (n k : ℕ) :
    let a := -2 * (2 * Q + X ^ 2 * S - X) * (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4))⁻¹
    let b := X * (X + S) * (2 * (1 - X ^ 2))⁻¹
    (trinomialCoefficient n k : ℚ) = coeff (2 * n) (a * b ^ k) := by
  let a := -2 * (2 * Q + X ^ 2 * S - X) * (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4))⁻¹
  let b := X * (X + S) * (2 * (1 - X ^ 2))⁻¹
  change (trinomialCoefficient n k : ℚ) = coeff (2 * n) (a * b ^ k)
  let U : PowerSeries ℚ := 1 - X ^ 2
  let d := (1 + X ^ 2) * S - 2 * X
  let ρ := rescale (-1 : ℚ)
  have hq : 2 * Q = S - X := by
    apply root_unique (by norm_num [hS0, hQ0, map_ofNat])
    linear_combination 2 * hQ - hS
  have hd : (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4) = -S * d := by
    dsimp only [d]
    linear_combination (1 + X ^ 2) * hS
  have hn : 2 * Q + X ^ 2 * S - X = d := by
    rw [hq]
    dsimp only [d]
    ring
  have ha : a * S * (S - X) = 4 := by
    let v := Q * (-S * d)
    have hv : constantCoeff v ≠ 0 := by simp [v, d, hS0, hQ0]
    have hi := PowerSeries.mul_inv_cancel v hv
    have e : a * v = -2 * d := by
      dsimp only [a]
      rw [hn, hd]
      change (-2 * d * v⁻¹) * v = _
      rw [mul_assoc, mul_comm v⁻¹ v, hi, mul_one]
    have ef : a * Q * S = 2 := by
      apply cancel_unit (u := d) (by simp [d, hS0])
      dsimp only [v] at e
      linear_combination -e
    rw [← hq]
    linear_combination 2 * ef
  have hu : constantCoeff (2 * U) ≠ 0 := by norm_num [U, map_ofNat]
  have hb : 2 * U * b = X * (X + S) := by
    have hi := PowerSeries.mul_inv_cancel (2 * U) hu
    change (2 * U) * (X * (X + S) * (2 * U)⁻¹) = _
    rw [show (2 * U) * (X * (X + S) * (2 * U)⁻¹) =
      X * (X + S) * ((2 * U) * (2 * U)⁻¹) by ring, hi, mul_one]
  have hx : ρ X = -X := rescale_neg_one_X
  have hrS : ρ S = S := by
    apply root_unique
    · change constantCoeff (rescale (-1 : ℚ) S + S) ≠ 0
      simp [reflect_constant, hS0]
    · rw [hS]
      simpa only [map_pow, map_sub, map_mul, map_ofNat, hx, neg_sq] using congrArg ρ hS
  have hrU : ρ U = U := by simp [U, hx]
  have ha' : ρ a * S * (S + X) = 4 := by
    simpa only [map_mul, map_sub, map_ofNat, hrS, hx, sub_neg_eq_add] using congrArg ρ ha
  have hb' : 2 * U * ρ b = X * (X - S) := by
    have h := congrArg ρ hb
    simp only [map_mul, map_add, map_ofNat, hrU, hrS, hx] at h
    linear_combination h
  have hbs := beta_quadratic S b hS hb
  change U * b ^ 2 = _ at hbs
  have hbs' : U * (ρ b) ^ 2 = X ^ 2 * (ρ b + 1) := by
    have q := congrArg ρ hbs
    simpa only [map_mul, map_pow, map_add, map_one, hrU, hx, neg_sq] using q
  let G := fun i : ℕ => a * b ^ i + ρ a * (ρ b) ^ i
  have hpos : constantCoeff S ≠ 0 := by simp [hS0]
  have hsum : U * (a + ρ a) = 2 := by
    apply cancel_unit (u := 4 * S) (by norm_num [hS0, map_ofNat])
    dsimp only [U]
    linear_combination (S + X) * ha + (S - X) * ha' - S * (a + ρ a) * hS
  have hdiff : S * (a - ρ a) = X * (a + ρ a) := by
    apply cancel_unit hpos
    linear_combination ha - ha'
  have hsum1 : U * (a * b + ρ a * ρ b) = X ^ 2 * (a + ρ a) := by
    apply cancel_unit (u := 2) (by norm_num [map_ofNat])
    linear_combination a * hb + ρ a * hb' + X * hdiff
  have h0 : G 0 = 2 + X ^ 2 * G 0 := by
    simp only [G, pow_zero, mul_one]
    unfold U at hsum
    linear_combination hsum
  have h1 : G 1 = X ^ 2 * (G 1 + G 0) := by
    simp only [G, pow_one, pow_zero, mul_one]
    unfold U at hsum1
    linear_combination hsum1
  have hcA : constantCoeff a = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) ha
    simp [hS0, map_ofNat] at h
    linear_combination h / 4
  have hcB : constantCoeff b = 0 := by
    have h := congrArg (constantCoeff (R := ℚ)) hb
    simpa [U, map_ofNat] using h
  have hcA' : constantCoeff (ρ a) = 1 := (reflect_constant a).trans hcA
  have hcB' : constantCoeff (ρ b) = 0 := (reflect_constant b).trans hcB
  have h : coeff (2 * n) (G k) = 2 * (trinomialCoefficient n k : ℚ) :=
    coeff_columns G h0 h1 (column_step a (ρ a) b (ρ b) hbs hbs')
      (by norm_num [G, hcA, hcA']) (fun j => by simp [G, hcB, hcB', pow_succ]) n k
  have hr : G k = a * b ^ k + ρ (a * b ^ k) := by simp [G]
  rw [hr, map_add] at h
  change coeff (2 * n) (a * b ^ k) + coeff (2 * n) (rescale (-1 : ℚ) (a * b ^ k)) = _ at h
  rw [coeff_rescale, pow_mul, show (-1 : ℚ) ^ (2 : ℕ) = 1 by decide, one_pow, one_mul] at h
  linear_combination -h / 2

end TrinomialRiordan

/-- **Trinomial coefficients from an algebraic Riordan array.** Write $\binom{n}{k}_2$ for the
trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and $[t^m]\,F$ for the
coefficient of $t^m$ in a formal power series $F$ over $\mathbb{Q}$. Let $S$ and $Q$ be power
series over $\mathbb{Q}$ with $S^2 = 4 - 3t^2$, $S(0) = 2$, $2Q^2 = 2 - t^2 - tS$ and $Q(0) = 1$,
and put
$$\alpha = \frac{-2\,(2Q + t^2 S - t)}{Q\,(3t^4 + 2tS - t^2 - 4)}, \qquad
\beta = \frac{t\,(t + S)}{2\,(1 - t^2)}.$$
Then $\binom{n}{k}_2 = [t^{2n}]\,\alpha\,\beta^k$ for all natural numbers $n$ and $k$.

In the paper $S = \sqrt{4 - 3t^2}$ and $\sqrt{2}\,Q = \sqrt{2 - t^2 - t\sqrt{4 - 3t^2}}$; since
$\sqrt{8 - 6t^2} = \sqrt{2}\,S$, the factors $\sqrt{2}$ in its formula for $\alpha$ cancel.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 6 (`jis-2025-25.3.5-thm-6`). -/
public theorem trinomialCoefficient_eq_coeff_alpha_mul_beta_pow (S Q : PowerSeries ℚ)
    (hS : S ^ 2 = 4 - 3 * X ^ 2) (hS0 : constantCoeff S = 2)
    (hQ : 2 * Q ^ 2 = 2 - X ^ 2 - X * S) (hQ0 : constantCoeff Q = 1) (n k : ℕ) :
    let α := -2 * (2 * Q + X ^ 2 * S - X) * (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4))⁻¹
    let β := X * (X + S) * (2 * (1 - X ^ 2))⁻¹
    (trinomialCoefficient n k : ℚ) = coeff (2 * n) (α * β ^ k) := by
  exact TrinomialRiordan.algebraic_columns S Q hS hS0 hQ hQ0 n k

end MetaMathlibExt
