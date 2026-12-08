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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted trinomial diagonals

We encode the signed diagonal in powers of `P = X - X ^ 2 + X ^ 3`.
Differentiation accounts for the weight, and the resulting geometric sum is evaluated by
splitting `X * P' / (1 - P)` into `X / (1 - X) - 2 * X ^ 2 / (1 + X ^ 2)`.
For the unsigned diagonal scaled by `2 ^ n`, we instead use `P = 2 * X + 4 * X ^ 2 + 8 * X ^ 3`.
The coefficients of `X * P' / (1 - P)` match every third positive-index term of A075115.
-/

namespace MetaMathlibExt

open Polynomial
open scoped BigOperators PowerSeries

private noncomputable def diagonalPoly : Polynomial ℚ := X - X ^ 2 + X ^ 3

private theorem coeff_eval₂_C_mul_X (p : Polynomial ℕ) (a : ℚ) (k : ℕ) :
    (p.eval₂ (Nat.castRingHom (Polynomial ℚ)) (C a * X)).coeff k =
      (p.coeff k : ℚ) * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial j c =>
    rw [eval₂_monomial, mul_pow, ← C_pow,
      show (Nat.castRingHom (Polynomial ℚ)) c = C (c : ℚ) by simp,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases h : j = k
    · subst j
      simp
    · simp [Ne.symm h]

private theorem coeff_shifted_trinomial_pow (a b : ℚ) (m k : ℕ)
    (p : Polynomial ℚ) (hp : p = C a * X * (1 + C b * X + (C b * X) ^ 2)) :
    (p ^ m).coeff (k + m) = (trinomialCoefficient m k : ℚ) * a ^ m * b ^ k := by
  let q : Polynomial ℕ := 1 + X + X ^ 2
  have hp' : p = C a * X * q.eval₂ (Nat.castRingHom (Polynomial ℚ)) (C b * X) := by
    rw [hp]
    simp only [q, eval₂_add, eval₂_one, eval₂_X, eval₂_X_pow]
  rw [hp', mul_pow, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul, ← eval₂_pow,
    coeff_eval₂_C_mul_X]
  change a ^ m * ((trinomialCoefficient m k : ℚ) * b ^ k) = _
  ring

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

-- Terms beyond the diagonal's upper limit have degree strictly below `n`.
private theorem sum_weighted_coeff (p : Polynomial ℚ) (hp : p.natDegree ≤ 3) (n : ℕ)
    (hn : 0 < n) :
    (∑ k ∈ Finset.range (2 * n / 3 + 1), (p ^ (n - k)).coeff n * n / (n - k : ℕ)) =
      (X * derivative p * ∑ j ∈ Finset.range n, p ^ j).coeff n := by
  let F (j : ℕ) := (X * derivative p * p ^ j).coeff n
  have hs : Finset.range (2 * n / 3 + 1) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  calc
    _ = ∑ k ∈ Finset.range (2 * n / 3 + 1), F (n - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp (hs hk)
      dsimp only [F]
      rw [show n - 1 - k = n - k - 1 by omega, coeff_weighted _ _ _ (by omega)]
    _ = ∑ k ∈ Finset.range n, F (n - 1 - k) := by
      apply Finset.sum_subset hs
      intro k hk hnot
      have hkn := Finset.mem_range.mp hk
      have hz : (p ^ (n - k)).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have hd := natDegree_pow_le_of_le (n - k) hp
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      dsimp only [F]
      rw [show n - 1 - k = n - k - 1 by omega, coeff_weighted _ _ _ (by omega),
        hz, zero_mul, zero_div]
    _ = ∑ j ∈ Finset.range n, F j := Finset.sum_range_reflect F n
    _ = _ := by simp [F, Finset.mul_sum]

-- Multiplying by `1 - p` determines the series. The omitted geometric tail starts
-- above degree `n` because both `p` and the series on the right are divisible by `X`.
private theorem coeff_weighted_geom (p : Polynomial ℚ) (H : ℚ⟦X⟧)
    (hp : PowerSeries.constantCoeff (p : ℚ⟦X⟧) = 0) (hH : PowerSeries.constantCoeff H = 0)
    (heq : (1 - (p : ℚ⟦X⟧)) * H = ((X * derivative p : Polynomial ℚ) : ℚ⟦X⟧)) (n : ℕ) :
    (X * derivative p * ∑ j ∈ Finset.range n, p ^ j).coeff n = PowerSeries.coeff n H := by
  let q : ℚ⟦X⟧ := p
  let d : ℚ⟦X⟧ := (X * derivative p : Polynomial ℚ)
  have hu : IsUnit (1 - q) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [q, hp])
  have hsum : d * (∑ j ∈ Finset.range n, q ^ j) = H * (1 - q ^ n) := by
    apply hu.mul_left_cancel
    calc
      _ = d * ((1 - q) * ∑ j ∈ Finset.range n, q ^ j) := by ring
      _ = _ := by
        rw [mul_neg_geom_sum, ← (show (1 - q) * H = d from heq)]
        ring
  have htail : PowerSeries.coeff n (H * q ^ n) = 0 := by
    have hdiv : (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣ H * q ^ n := by
      rw [pow_succ']
      exact mul_dvd_mul (PowerSeries.X_dvd_iff.mpr hH)
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hp) n)
    exact PowerSeries.X_pow_dvd_iff.mp hdiv n n.lt_succ_self
  have hc := congrArg (PowerSeries.coeff (R := ℚ) n) hsum
  rw [mul_sub, mul_one, map_sub, htail, sub_zero] at hc
  have hcast : ((X * derivative p * ∑ j ∈ Finset.range n, p ^ j : Polynomial ℚ) : ℚ⟦X⟧) =
      d * ∑ j ∈ Finset.range n, q ^ j := by
    rw [Polynomial.coe_mul]
    congr 1
    exact map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) _ _ |>.trans (by
      simp [q, Polynomial.coe_pow])
  rw [← Polynomial.coeff_coe, hcast, hc]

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
  rw [coeff_weighted_geom diagonalPoly H (by simp [diagonalPoly])
    (by simp [H, x]) hH]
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
  have hp : diagonalPoly.natDegree ≤ 3 := by
    unfold diagonalPoly
    exact natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (by simp)) (by simp)
  have heq : (∑ k ∈ Finset.range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ) * (-1) ^ k) =
      1 - 2 * (if 2 ≤ n then evenGeomCoeff (n - 2) else 0) := by
    rw [← coeff_diagonalGeom n hn, ← sum_weighted_coeff diagonalPoly hp n hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hc := coeff_shifted_trinomial_pow 1 (-1) (n - k) k diagonalPoly
      (by simp only [diagonalPoly, map_one, one_mul, map_neg]; ring)
    rw [show k + (n - k) = n by omega, one_pow, mul_one] at hc
    rw [hc, ← div_mul_eq_mul_div₀]
    ring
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

private noncomputable def doubledDiagonalPoly : Polynomial ℚ := C 2 * X + C 4 * X ^ 2 + C 8 * X ^ 3

-- Eliminating the intermediate terms gives `S^9 = 2*S^6 + 4*S^3 + 8` for the shift `S`.
private theorem stride_three (l : ℕ → ℤ)
    (hl : ∀ m, l (m + 3) = 2 * l (m + 2) - 2 * l (m + 1) + 2 * l m) (m : ℕ) :
    l (3 * (m + 3)) = 2 * l (3 * (m + 2)) + 4 * l (3 * (m + 1)) + 8 * l (3 * m) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  let j := 3 * m
  change l (j + 9) = 2 * l (j + 6) + 4 * l (j + 3) + 8 * l j
  linear_combination hl (j + 6) + 2 * hl (j + 5) + 2 * hl (j + 4) + 4 * hl (j + 1) + 4 * hl j

private theorem coeff_doubledDiagonalGeom (l : ℕ → ℤ) (hl0 : l 0 = 3) (hl1 : l 1 = 2)
    (hl2 : l 2 = 0) (hl : ∀ m, l (m + 3) = 2 * l (m + 2) - 2 * l (m + 1) + 2 * l m)
    (n : ℕ) (hn : 0 < n) :
    (X * derivative doubledDiagonalPoly * ∑ j ∈ Finset.range n, doubledDiagonalPoly ^ j).coeff n =
      (l (3 * n) : ℚ) := by
  let x : ℚ⟦X⟧ := PowerSeries.X
  let p : ℚ⟦X⟧ := doubledDiagonalPoly
  let L : ℚ⟦X⟧ := PowerSeries.mk fun m => (l (3 * m) : ℚ)
  let H := L - PowerSeries.C 3
  have hp : p = PowerSeries.C 2 * x + PowerSeries.C 4 * x ^ 2 + PowerSeries.C 8 * x ^ 3 := by
    simp [p, doubledDiagonalPoly, x]
  have h₃ : l 3 = 2 := by
    simpa [hl0, hl1, hl2] using hl 0
  have h₆ : l 6 = 12 := by
    have h₄ := hl 1
    have h₅ := hl 2
    have h₆ := hl 3
    norm_num [hl1, hl2, h₃] at h₄ h₅ h₆
    omega
  have hXL (i : ℕ) : PowerSeries.coeff i (x * L) =
      if 1 ≤ i then (l (3 * (i - 1)) : ℚ) else 0 := by
    simpa [x, L] using PowerSeries.coeff_X_pow_mul' L 1 i
  have hL : (1 - p) * L = PowerSeries.C 3 - PowerSeries.C 4 * x - PowerSeries.C 4 * x ^ 2 := by
    apply PowerSeries.ext
    intro i
    rw [hp]
    simp only [sub_mul, one_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
      hXL, PowerSeries.coeff_C, x, PowerSeries.coeff_X, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow, L, PowerSeries.coeff_mk]
    rcases i with _ | _ | _ | i
    · norm_num [hl0]
    · norm_num [h₃, hl0]
    · norm_num [h₆, h₃, hl0]
    · simp only [ite_eq_right (show i + 3 ≠ 0 by omega),
        ite_eq_left (show 1 ≤ i + 3 by omega),
        ite_eq_left (show 2 ≤ i + 3 by omega), ite_eq_left (show 3 ≤ i + 3 by omega),
        ite_eq_right (show i + 3 ≠ 1 by omega), ite_eq_right (show i + 3 ≠ 2 by omega),
        show i + 3 - 1 = i + 2 by omega, show i + 3 - 2 = i + 1 by omega,
        show i + 3 - 3 = i by omega, mul_zero, sub_zero]
      have h : (l (3 * (i + 3)) : ℚ) =
          2 * l (3 * (i + 2)) + 4 * l (3 * (i + 1)) + 8 * l (3 * i) := by
        exact_mod_cast stride_three l hl i
      linear_combination h
  have hd : ((X * derivative doubledDiagonalPoly : Polynomial ℚ) : ℚ⟦X⟧) =
      PowerSeries.C 2 * x + PowerSeries.C 8 * x ^ 2 + PowerSeries.C 24 * x ^ 3 := by
    simp only [doubledDiagonalPoly, derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, zero_mul, zero_add, mul_one, Polynomial.coe_mul, Polynomial.coe_add,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, x]
    norm_num [map_ofNat]
    ring
  have hH : (1 - p) * H = ((X * derivative doubledDiagonalPoly : Polynomial ℚ) : ℚ⟦X⟧) := by
    rw [hd]
    dsimp only [H]
    rw [mul_sub, hL, hp]
    simp only [map_ofNat]
    ring
  have hp₀ : PowerSeries.constantCoeff p = 0 := by simp [hp, x]
  have hH₀ : PowerSeries.constantCoeff H = 0 := by
    simp [H, L, PowerSeries.constantCoeff_mk, hl0]
  rw [coeff_weighted_geom doubledDiagonalPoly H hp₀ hH₀ hH]
  simp [H, L, PowerSeries.coeff_C, hn.ne']

-- In the source display the subscript `2` belongs to the binomial coefficient,
-- not to the denominator `n - k`. Multiplying the displayed identity by `2 ^ n`
-- gives the rational-valued equality below.
/-- **Weighted diagonal sums of trinomial coefficients and the sequence A075115.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$. Let
$(\lambda_m)$ be the integer sequence with $\lambda_0 = 3$, $\lambda_1 = 2$, $\lambda_2 = 0$ and
$\lambda_{m+3} = 2\lambda_{m+2} - 2\lambda_{m+1} + 2\lambda_m$ (OEIS A075115). For every natural
number $n \ge 1$,
$2^n \sum_{k=0}^{\lfloor 2n/3 \rfloor} \binom{n-k}{k}_2 \frac{n}{n-k} = \lambda_{3n}$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Corollary 33 (`jis-2025-25.3.5-cor-33`). -/
public theorem two_pow_mul_sum_trinomialCoefficient_diagonal_weighted (l : ℕ → ℤ)
    (hl0 : l 0 = 3) (hl1 : l 1 = 2) (hl2 : l 2 = 0)
    (hl : ∀ n, l (n + 3) = 2 * l (n + 2) - 2 * l (n + 1) + 2 * l n) (n : ℕ) (hn : 0 < n) :
    2 ^ n * ∑ k ∈ Finset.range (2 * n / 3 + 1),
        (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ) = l (3 * n) := by
  have hp : doubledDiagonalPoly.natDegree ≤ 3 := by
    unfold doubledDiagonalPoly
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  rw [← coeff_doubledDiagonalGeom l hl0 hl1 hl2 hl n hn,
    ← sum_weighted_coeff doubledDiagonalPoly hp n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  have hc := coeff_shifted_trinomial_pow 2 2 (n - k) k doubledDiagonalPoly
    (by simp only [doubledDiagonalPoly, map_ofNat]; ring)
  rw [show k + (n - k) = n by omega, mul_assoc, ← pow_add,
    show n - k + k = n by omega] at hc
  rw [hc, ← mul_div_assoc]
  ring

end MetaMathlibExt
