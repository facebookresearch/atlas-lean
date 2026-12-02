/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating weighted trinomial diagonals

We encode the signed diagonal in powers of `P = X - X ^ 2 + X ^ 3`.
Differentiation accounts for the weight, and the resulting geometric sum is evaluated by
splitting `X * P' / (1 - P)` into `X / (1 - X) - 2 * X ^ 2 / (1 + X ^ 2)`.
-/

namespace MetaMathlibExt

open Polynomial
open scoped BigOperators PowerSeries

private noncomputable def diagonalPoly : Polynomial ℚ := X - X ^ 2 + X ^ 3

private theorem coeff_eval₂_neg_X (p : Polynomial ℕ) (k : ℕ) :
    (p.eval₂ (Nat.castRingHom (Polynomial ℚ)) (-X : Polynomial ℚ)).coeff k =
      (p.coeff k : ℚ) * (-1) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial j a =>
    have hpow : (-X : Polynomial ℚ) ^ j = C ((-1 : ℚ) ^ j) * X ^ j := by
      have hx : (-X : Polynomial ℚ) = C (-1 : ℚ) * X := by simp
      rw [hx, mul_pow, C_pow]
    rw [eval₂_monomial, hpow, show (Nat.castRingHom (Polynomial ℚ)) a = C (a : ℚ) by simp,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases h : j = k
    · subst j
      simp
    · simp [Ne.symm h]

private theorem coeff_diagonalPoly_pow (m k : ℕ) :
    (diagonalPoly ^ m).coeff (k + m) = (trinomialCoefficient m k : ℚ) * (-1) ^ k := by
  let q : Polynomial ℕ := 1 + X + X ^ 2
  have hP : diagonalPoly = X * q.eval₂ (Nat.castRingHom (Polynomial ℚ)) (-X) := by
    simp only [diagonalPoly, q, eval₂_add, eval₂_one, eval₂_X, eval₂_X_pow]
    ring
  rw [hP, mul_pow, coeff_X_pow_mul, ← eval₂_pow]
  exact coeff_eval₂_neg_X (q ^ m) k

private theorem coeff_weighted (p : Polynomial ℚ) (n m : ℕ) (hm : 0 < m) :
    (X * derivative p * p ^ (m - 1)).coeff n = (p ^ m).coeff n * n / m := by
  have hder : (X * derivative (p ^ m)).coeff n = (p ^ m).coeff n * n := by
    cases n <;> simp [coeff_derivative]
  have hh : X * derivative (p ^ m) = C (m : ℚ) * (X * derivative p * p ^ (m - 1)) := by
    rw [derivative_pow]
    ring
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hh, coeff_C_mul] at hder
  apply (eq_div_iff hmq).2
  rwa [mul_comm]

private theorem coeff_diagonalPoly_pow_zero (n m : ℕ) (h : 3 * m < n) :
    (diagonalPoly ^ m).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have hd : diagonalPoly.natDegree ≤ 3 := by
    unfold diagonalPoly
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_sub_le _ _).trans (by simp)
    · simp
  have hb := natDegree_pow_le_of_le m hd
  omega

/-- The coefficients of the geometric series with ratio `-X ^ 2`. -/
private def evenGeomCoeff (n : ℕ) : ℚ :=
  if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

private theorem evenGeomCoeff_add_two (n : ℕ) :
    evenGeomCoeff (n + 2) + evenGeomCoeff n = 0 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    rw [evenGeomCoeff, evenGeomCoeff, Nat.add_mod n 2 4, h] <;> norm_num

private theorem coeff_diagonalGeom (n : ℕ) (hn : 0 < n) :
    (X * derivative diagonalPoly * ∑ j ∈ Finset.range n, diagonalPoly ^ j).coeff n =
      1 - 2 * (if 2 ≤ n then evenGeomCoeff (n - 2) else 0) := by
  let x : ℚ⟦X⟧ := PowerSeries.X
  let p : ℚ⟦X⟧ := diagonalPoly
  let d : ℚ⟦X⟧ := (X * derivative diagonalPoly : Polynomial ℚ)
  let A : ℚ⟦X⟧ := PowerSeries.mk fun _ => 1
  let B : ℚ⟦X⟧ := PowerSeries.mk evenGeomCoeff
  let H : ℚ⟦X⟧ := x * A - PowerSeries.C 2 * (x ^ 2 * B)
  have hA : (1 - x) * A = 1 := by
    apply PowerSeries.ext
    rintro (_ | i)
    · simp [x, A]
    · simp [sub_mul, x, A, PowerSeries.coeff_succ_X_mul]
  have hB : (1 + x ^ 2) * B = 1 := by
    apply PowerSeries.ext
    rintro (_ | _ | i)
    · simp [add_mul, x, B, evenGeomCoeff]
    · simp [add_mul, x, B, evenGeomCoeff, PowerSeries.coeff_X_pow_mul']
    · change PowerSeries.coeff (i + 2) ((1 + x ^ 2) * B) = PowerSeries.coeff (i + 2) 1
      rw [add_mul, map_add, one_mul, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_one]
      simp [B, evenGeomCoeff_add_two]
  have hp : p = x - x ^ 2 + x ^ 3 := by simp [p, diagonalPoly, x, Polynomial.coe_sub]
  have hd : d = x * (1 - PowerSeries.C 2 * x + PowerSeries.C 3 * x ^ 2) := by
    simp only [d, diagonalPoly, derivative_add, derivative_sub, derivative_X, derivative_X_pow,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_pow, Nat.cast_ofNat, x]
    norm_num
  have hH : (1 - p) * H = d := by
    rw [hd, hp]
    calc
      _ = x * (1 + x ^ 2) * ((1 - x) * A) -
          PowerSeries.C 2 * x ^ 2 * (1 - x) * ((1 + x ^ 2) * B) := by
        dsimp only [H]
        ring
      _ = _ := by
        simp only [hA, hB, mul_one, map_ofNat]
        ring
  have hu : IsUnit (1 - p) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hp, x])
  have hsum : d * (∑ j ∈ Finset.range n, p ^ j) = H * (1 - p ^ n) := by
    apply hu.mul_left_cancel
    calc
      _ = d * ((1 - p) * ∑ j ∈ Finset.range n, p ^ j) := by ring
      _ = _ := by rw [mul_neg_geom_sum, ← hH]; ring
  have hpX : x ∣ p := PowerSeries.X_dvd_iff.mpr (by simp [hp, x])
  have hHX : x ∣ H := by
    apply PowerSeries.X_dvd_iff.mpr
    simp [H, x]
  have htail : PowerSeries.coeff n (H * p ^ n) = 0 := by
    have hdiv : x ^ (n + 1) ∣ H * p ^ n := by
      rw [pow_succ, mul_comm (x ^ n)]
      exact mul_dvd_mul hHX (pow_dvd_pow_of_dvd hpX n)
    exact PowerSeries.X_pow_dvd_iff.mp hdiv n n.lt_succ_self
  have hcoeff := congrArg (PowerSeries.coeff (R := ℚ) n) hsum
  rw [mul_sub, mul_one, map_sub, htail, sub_zero] at hcoeff
  have hcast : ((X * derivative diagonalPoly * ∑ j ∈ Finset.range n,
      diagonalPoly ^ j : Polynomial ℚ) : ℚ⟦X⟧) = d * ∑ j ∈ Finset.range n, p ^ j := by
    rw [Polynomial.coe_mul]
    congr 1
    exact map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) _ _ |>.trans (by
      simp [p, Polynomial.coe_pow])
  rw [← Polynomial.coeff_coe, hcast, hcoeff]
  have hxA : PowerSeries.coeff n (x * A) = 1 := by
    cases n with
    | zero => omega
    | succ n => simp [x, A, PowerSeries.coeff_succ_X_mul]
  simp [H, x, hxA, B, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

/-- **Alternating weighted diagonal sum of trinomial coefficients.** Write $\binom{n}{k}_2$ for
the trinomial coefficient, the coefficient of $t^k$ in $(1+t+t^2)^n$. For every integer $n > 0$
let $S_n = \sum_{k=0}^{\lfloor 2n/3 \rfloor} \binom{n-k}{k}_2 \frac{n}{n-k} (-1)^k$, a rational
number. Then $S_n = 1$ if $n \equiv 1$ or $n \equiv 3 \pmod 4$, $S_n = -1$ if
$n \equiv 2 \pmod 4$, and $S_n = 3$ if $n \equiv 0 \pmod 4$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Corollary 35 (`jis-2025-25.3.5-cor-35`). -/
public theorem sum_trinomialCoefficient_diagonal_alternating (n : ℕ) (hn : 0 < n) :
    let S := ∑ k ∈ Finset.range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ) * (-1) ^ k
    (n % 4 = 1 ∨ n % 4 = 3 → S = 1) ∧ (n % 4 = 2 → S = -1) ∧ (n % 4 = 0 → S = 3) := by
  let F (j : ℕ) := (X * derivative diagonalPoly * diagonalPoly ^ j).coeff n
  have hs : Finset.range (2 * n / 3 + 1) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have heq : (∑ k ∈ Finset.range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ) * (-1) ^ k) =
      1 - 2 * (if 2 ≤ n then evenGeomCoeff (n - 2) else 0) := by
    calc
      _ = ∑ k ∈ Finset.range (2 * n / 3 + 1), F (n - 1 - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp (hs hk)
        have hcoeff := coeff_diagonalPoly_pow (n - k) k
        rw [show k + (n - k) = n by omega] at hcoeff
        dsimp only [F]
        rw [show n - 1 - k = n - k - 1 by omega,
          coeff_weighted _ _ _ (by omega), hcoeff]
        ring
      _ = ∑ k ∈ Finset.range n, F (n - 1 - k) := by
        apply Finset.sum_subset hs
        intro k hk hnot
        have hkn := Finset.mem_range.mp hk
        have hcut : 3 * (n - k) < n := by
          simp only [Finset.mem_range, not_lt] at hnot
          omega
        dsimp only [F]
        rw [show n - 1 - k = n - k - 1 by omega,
          coeff_weighted _ _ _ (by omega), coeff_diagonalPoly_pow_zero _ _ hcut, zero_mul, zero_div]
      _ = ∑ j ∈ Finset.range n, F j := Finset.sum_range_reflect F n
      _ = _ := by
        simpa [F, Finset.mul_sum, finsetSum_coeff] using coeff_diagonalGeom n hn
  dsimp only
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    all_goals
      by_cases hn₂ : 2 ≤ n
      · have h0 : (n - 2) % 4 ≠ 0 := by omega
        have h2 : (n - 2) % 4 ≠ 2 := by omega
        simp [hn₂, evenGeomCoeff, h0, h2]
      · simp [hn₂]
  · intro h
    have hn₂ : 2 ≤ n := by omega
    have h0 : (n - 2) % 4 = 0 := by omega
    norm_num [hn₂, evenGeomCoeff, h0]
  · intro h
    have hn₂ : 2 ≤ n := by omega
    have h2 : (n - 2) % 4 = 2 := by omega
    norm_num [hn₂, evenGeomCoeff, h2]

end MetaMathlibExt
