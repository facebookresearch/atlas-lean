/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.TrinomialConvolution

/-!
# Trinomial coefficients along lines from a square-root series

For natural numbers `n`, `a`, `b` and `k` with `2 * a ≤ b`, `trinomialCoefficient_eq_coeff_sqrt`
says that `2 ^ ((b - a) * k)` times the trinomial coefficient in row `n + a * k` and column
`n + b * k` equals the coefficient of `t ^ (n + b * k)` in `S⁻¹ * (1 - t - S) ^ ((b - a) * k)`,
where `S` is a power series over `ℚ` with `S ^ 2 = 1 - 2 * t - 3 * t ^ 2` and `S(0) = 1`.
Both sides agree on every diagonal `2 ^ m * T(N, N + m)` by induction on `N`, from the
three-term row recurrence and the identity
`(1 - t - S) ^ 2 + 2 * t * (1 - t - S) + 4 * t ^ 2 = 2 * (1 - t - S)`.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, Theorem 38.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.html>
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private theorem ps_D_mul_E (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) :
    (1 - X - S) * (1 - X + S) = 4 * X ^ 2 := by
  linear_combination -hS

private theorem ps_D_factor (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) :
    (1 - X - S) = X ^ 2 * (4 * (1 - X + S)⁻¹) := by
  have hE : (1 - X + S) * (1 - X + S)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hS0])
  have hDV := ps_D_mul_E S hS
  calc (1 - X - S) = (1 - X - S) * ((1 - X + S) * (1 - X + S)⁻¹) := by rw [hE, mul_one]
    _ = X ^ 2 * (4 * (1 - X + S)⁻¹) := by rw [← mul_assoc, hDV]; ring

private theorem ps_coeff_vanish (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) (m t : ℕ) (ht : t < 2 * m) :
    coeff t (S⁻¹ * (1 - X - S) ^ m) = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have hD := ps_D_factor S hS hS0
    have hpow : (1 - X - S : PowerSeries ℚ) ^ (m + 1) =
        X ^ (2 * (m + 1)) * (4 * (1 - X + S)⁻¹) ^ (m + 1) := by
      rw [hD, mul_pow, ← pow_mul]
    have hcomm : S⁻¹ * (X ^ (2 * (m + 1)) * (4 * (1 - X + S)⁻¹) ^ (m + 1)) =
        X ^ (2 * (m + 1)) * (S⁻¹ * (4 * (1 - X + S)⁻¹) ^ (m + 1)) := by ring
    rw [hpow, hcomm, coeff_X_pow_mul', ite_eq_right (by omega : ¬2 * (m + 1) ≤ t)]

private theorem ps_coeff_Sinv_zero (S : PowerSeries ℚ) (hS0 : constantCoeff S = 1) :
    coeff 0 S⁻¹ = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hS0, inv_one]

private theorem ps_D_identity (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) :
    2 * (1 - X - S) = (1 - X - S) ^ 2 + 2 * X * (1 - X - S) + 4 * X ^ 2 := by
  linear_combination -hS

private theorem ps_F_zero (S : PowerSeries ℚ) (hS0 : constantCoeff S = 1) :
    S⁻¹ = S⁻¹ * (1 - X - S) + X * S⁻¹ + 1 := by
  have hSunit : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel S (by simp [hS0])
  linear_combination hSunit

private theorem ps_F_step (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (j : ℕ) :
    2 * (S⁻¹ * (1 - X - S) ^ (j + 1)) =
      S⁻¹ * (1 - X - S) ^ (j + 2) + 2 * (X * (S⁻¹ * (1 - X - S) ^ (j + 1))) +
        2 * (2 * (X ^ 2 * (S⁻¹ * (1 - X - S) ^ j))) := by
  have hD := ps_D_identity S hS
  have h1 : (1 - X - S : PowerSeries ℚ) ^ (j + 2) = (1 - X - S) ^ j * (1 - X - S) ^ 2 := by
    rw [pow_add]
  have h2 : (1 - X - S : PowerSeries ℚ) ^ (j + 1) = (1 - X - S) ^ j * (1 - X - S) := by
    rw [pow_add, pow_one]
  rw [h1, h2]
  linear_combination (S⁻¹ * (1 - X - S) ^ j) * hD

private theorem ps_coeff_two_mul (F : PowerSeries ℚ) (t : ℕ) :
    coeff t (2 * F) = 2 * coeff t F := by
  rw [two_mul, map_add, ← two_mul]

private theorem diag_coeff_eq (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) (N m : ℕ) :
    (2 : ℚ) ^ m * (trinomialCoefficient N (N + m) : ℚ) =
      coeff (N + m) (S⁻¹ * (1 - X - S) ^ m) := by
  induction N generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [add_zero, pow_zero, trinomialCoefficient_zero_zero, Nat.cast_one, mul_one,
        ps_coeff_Sinv_zero S hS0]
    | succ j =>
      simp only [Nat.zero_add]
      rw [trinomialCoefficient_zero_of_bound 0 (j + 1) (by omega), Nat.cast_zero, mul_zero]
      exact (ps_coeff_vanish S hS hS0 (j + 1) (j + 1) (by omega)).symm
  | succ N ih =>
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, add_zero, mul_one]
      have hcoeff : coeff (N + 1) S⁻¹ =
          coeff (N + 1) (S⁻¹ * (1 - X - S)) + coeff N S⁻¹ := by
        have hF := ps_F_zero S hS0
        have hcongr := congrArg (fun F => coeff (N + 1) F) hF
        simp only [map_add] at hcongr
        rw [coeff_succ_X_mul] at hcongr
        have h1 : coeff (N + 1) (1 : PowerSeries ℚ) = 0 := by
          rw [coeff_one, ite_eq_right (by omega : ¬N + 1 = 0)]
        rw [h1, add_zero] at hcongr
        exact hcongr
      by_cases h2 : 2 ≤ N + 1
      · have h10 : trinomialCoefficient 1 0 = 1 := by simp [trinomialCoefficient]
        have h12 : trinomialCoefficient 1 2 = 1 := by
          simp [trinomialCoefficient, Polynomial.coeff_one,
            Polynomial.coeff_X, Polynomial.coeff_X_pow]
        have hrec := sum_trinomialCoefficient_convolution N 1 (N - 1 : ℕ)
        norm_cast at hrec
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, h10, h12,
          trinomialCoefficient_one_one, mul_one, zero_add, add_zero, Nat.zero_le,
          Int.toNat_natCast, ite_true] at hrec
        have e0 : N - 1 + 1 = N := by omega
        have e1 : N - 1 + 2 = N + 1 := by omega
        have e2 : 2 + (N - 1) = N + 1 := by omega
        rw [e0, e1, e2] at hrec
        have hsymm : trinomialCoefficient N (N - 1) = trinomialCoefficient N (N + 1) := by
          have h := sum_trinomialCoefficient_convolution 0 N (-(N - 1 : ℕ))
          rw [Finset.sum_eq_single (N - 1)] at h
          · simpa [trinomialCoefficient_zero_zero,
              show 2 * (N : ℤ) + -(N - 1 : ℕ) = (N + 1 : ℕ) by omega,
              show (0 : ℤ) ≤ (N : ℤ) + 1 by omega] using h
          · intro i _ hi
            by_cases hpos : 0 ≤ -(N - 1 : ℕ) + (i : ℤ)
            · rw [ite_eq_left hpos]
              have hne : (-(N - 1 : ℕ) + (i : ℤ)).toNat ≠ 0 := by omega
              simp [trinomialCoefficient, Polynomial.coeff_one, hne]
            · rw [ite_eq_right hpos, zero_mul]
          · intro hnot
            exact (hnot (Finset.mem_range.mpr (by omega))).elim
        rw [hsymm] at hrec
        have hrec := hrec.symm
        have hih1 := ih 1
        simp only [pow_one] at hih1
        have hih0 := ih 0
        simp only [pow_zero, one_mul, add_zero, mul_one] at hih0
        have hcast : ((trinomialCoefficient (N + 1) (N + 1) : ℕ) : ℚ) =
            (trinomialCoefficient N (N + 1) : ℚ) + (trinomialCoefficient N N : ℚ) +
              (trinomialCoefficient N (N + 1) : ℚ) := by
          exact_mod_cast hrec
        rw [hcoeff, hcast]
        have hrw : (trinomialCoefficient N (N + 1) : ℚ) + (trinomialCoefficient N N : ℚ) +
            (trinomialCoefficient N (N + 1) : ℚ) =
            2 * (trinomialCoefficient N (N + 1) : ℚ) + (trinomialCoefficient N N : ℚ) := by
          ring
        rw [hrw, hih1, hih0]
      · have hN0 : N = 0 := by omega
        subst hN0
        have hT11 : trinomialCoefficient (0 + 1) (0 + 1) = 1 := trinomialCoefficient_one_one
        rw [hT11, Nat.cast_one, hcoeff]
        have hv : coeff (0 + 1) (S⁻¹ * (1 - X - S) : PowerSeries ℚ) = 0 := by
          have h := ps_coeff_vanish S hS hS0 1 (0 + 1) (by omega : 0 + 1 < 2 * 1)
          simpa [pow_one] using h
        rw [hv, ps_coeff_Sinv_zero S hS0, zero_add]
    | succ j =>
      have eK : N + 1 + (j + 1) = N + (j + 2) := by omega
      rw [eK]
      have h10 : trinomialCoefficient 1 0 = 1 := by simp [trinomialCoefficient]
      have h12 : trinomialCoefficient 1 2 = 1 := by
        simp [trinomialCoefficient, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
      have hrec := sum_trinomialCoefficient_convolution N 1 (N + j : ℕ)
      norm_cast at hrec
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, h10, h12,
        trinomialCoefficient_one_one, mul_one, zero_add, add_zero, Nat.zero_le,
          Int.toNat_natCast, ite_true] at hrec
      have er : 2 + (N + j) = N + (j + 2) := by omega
      have er1 : N + j + 1 = N + (j + 1) := by omega
      have er2 : N + j + 2 = N + (j + 2) := by omega
      rw [er, er1, er2] at hrec
      have hrec := hrec.symm
      have hpow : (2 : ℚ) ^ (j + 2) = 2 * (2 : ℚ) ^ (j + 1) := by
        rw [(by omega : j + 2 = (j + 1) + 1), pow_succ']
      have hpow' : (2 : ℚ) ^ (j + 1) = 2 * (2 : ℚ) ^ j := by rw [pow_succ']
      have hcast : ((trinomialCoefficient (N + 1) (N + (j + 2)) : ℕ) : ℚ) =
          (trinomialCoefficient N (N + (j + 2)) : ℚ) +
            (trinomialCoefficient N (N + (j + 1)) : ℚ) +
            (trinomialCoefficient N (N + j) : ℚ) := by
        exact_mod_cast (by simpa only [add_comm, add_left_comm, add_assoc] using hrec)
      have hih2 := ih (j + 2)
      have hih1 := ih (j + 1)
      have hih0 := ih j
      have hshift1 : coeff (N + (j + 2)) (X * (S⁻¹ * (1 - X - S) ^ (j + 1))) =
          coeff (N + (j + 1)) (S⁻¹ * (1 - X - S) ^ (j + 1)) := by
        have e : N + (j + 2) = (N + (j + 1)) + 1 := by omega
        rw [e]
        exact coeff_succ_X_mul _ _
      have hshift2 : coeff (N + (j + 2)) (X ^ 2 * (S⁻¹ * (1 - X - S) ^ j)) =
          coeff (N + j) (S⁻¹ * (1 - X - S) ^ j) := by
        have e : N + (j + 2) = (N + j) + 2 := by omega
        rw [e]
        exact coeff_X_pow_mul _ _ _
      have hL : (2 : ℚ) * ((2 : ℚ) ^ (j + 1) *
          (trinomialCoefficient (N + 1) (N + (j + 2)) : ℚ)) =
          coeff (N + (j + 2)) (S⁻¹ * (1 - X - S) ^ (j + 2)) +
            2 * coeff (N + (j + 1)) (S⁻¹ * (1 - X - S) ^ (j + 1)) +
            2 * (2 * coeff (N + j) (S⁻¹ * (1 - X - S) ^ j)) := by
        rw [hcast, ← mul_assoc, ← hpow, mul_add, mul_add, hih2]
        simp only [hpow, mul_assoc]
        rw [hih1, hpow', mul_assoc, hih0]
      have hR : (2 : ℚ) * coeff (N + (j + 2)) (S⁻¹ * (1 - X - S) ^ (j + 1)) =
          coeff (N + (j + 2)) (S⁻¹ * (1 - X - S) ^ (j + 2)) +
            2 * coeff (N + (j + 1)) (S⁻¹ * (1 - X - S) ^ (j + 1)) +
            2 * (2 * coeff (N + j) (S⁻¹ * (1 - X - S) ^ j)) := by
        have hF := ps_F_step S hS j
        have hcongr := congrArg (fun F => coeff (N + (j + 2)) F) hF
        simp only [ps_coeff_two_mul, map_add] at hcongr
        rw [hshift1, hshift2] at hcongr
        exact hcongr
      have h2eq : (2 : ℚ) * ((2 : ℚ) ^ (j + 1) *
          (trinomialCoefficient (N + 1) (N + (j + 2)) : ℚ)) =
          (2 : ℚ) * coeff (N + (j + 2)) (S⁻¹ * (1 - X - S) ^ (j + 1)) := by
        rw [hL, hR]
      exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2eq

/-- **Trinomial coefficients along lines from a square-root series.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and
$[t^m]\,F$ for the coefficient of $t^m$ in a formal power series $F$ over $\mathbb{Q}$. Let $S$
be a power series over $\mathbb{Q}$ with $S^2 = 1 - 2t - 3t^2$ and $S(0) = 1$. For natural
numbers $n, a, b, k$ with $2a \le b$,
$2^{(b-a)k} \binom{n+ak}{n+bk}_2 = [t^{n+bk}]\, S^{-1} (1 - t - S)^{(b-a)k}$.

Equivalently $\binom{n+ak}{n+bk}_2 = [t^n]\, S^{-1}
\left((1 - t - S)^{b-a} / (2^{b-a} t^b)\right)^k$, the paper's form, which allows integers
$a$ and $b$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 38 (`jis-2025-25.3.5-thm-38`). -/
public theorem trinomialCoefficient_eq_coeff_sqrt (n a b k : ℕ) (hab : 2 * a ≤ b)
    (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hS0 : constantCoeff S = 1) :
    2 ^ ((b - a) * k) * (trinomialCoefficient (n + a * k) (n + b * k) : ℚ) =
      coeff (n + b * k) (S⁻¹ * (1 - X - S) ^ ((b - a) * k)) := by
  have hab' : a ≤ b := by omega
  have hmul : (b - a) * k + a * k = b * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab']
  have hNm : n + a * k + (b - a) * k = n + b * k := by
    rw [Nat.add_assoc, add_comm (a * k) ((b - a) * k), hmul]
  have hmain := diag_coeff_eq S hS hS0 (n + a * k) ((b - a) * k)
  rw [hNm] at hmain
  exact hmain

end

end MetaMathlibExt
