/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.NhdsWithin
import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms
import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomialsExtendedCarlitzBetaEqTsum
import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomialsTendstoQInterpolantDivQBracket
import MathlibExt.Combinatorics.Enumerative.QFallingFactorialSums

/-!
# Extended Carlitz $q$-Bernoulli numbers, $q$-Stirling expansions, and Bernoulli limits

This module completes the formalization of Bakir Farhi's results on extended Carlitz
$q$-Bernoulli numbers:
* `MetaMathlibExt.tendsto_qInterpolant_div_qBracket'`: second closed form for the limit
  $\lim_{x \to 0} P(q^x)/[x]$ of the $q$-falling-factorial sum interpolant.
* `MetaMathlibExt.extendedCarlitzBeta_eq_sum_qStirling`: expansion of the extended Carlitz
  $q$-Bernoulli numbers $\beta_n^{(r)}$ in Carlitz's $q$-Stirling numbers of the second kind,
  together with the equivalence of the two closed forms for the coefficients $\varphi_r(q, k)$.
* `MetaMathlibExt.tendsto_tsum_qBracket_bernoulli`: convergence of the infinite series
  $\sum_{k=0}^\infty (r q^{rk} - (n+r) q^{(r+1)k}) [k]^{n-1}$ to the Bernoulli number $B_n$ as
  $q \to 1^-$.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85,
  Corollary 2.12, Theorem 2.13, and Proposition 2.17.
-/

namespace MetaMathlibExt

open Filter Finset Topology

@[expose] public section

namespace CarlitzTypeQPolynomialsComplete

/-- For real `q > 0` with `q ≠ 1`, `[n] ≠ 0` for every positive natural number `n`. -/
private theorem qBracket_natCast_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {n : ℕ}
    (hn : n ≠ 0) : qBracket q (n : ℝ) ≠ 0 := by
  have hpow : q ^ n ≠ 1 := fun h => hq1 ((pow_eq_one_iff_of_nonneg hq0.le hn).mp h)
  rw [qBracket, Real.rpow_natCast]
  exact div_ne_zero (sub_ne_zero.mpr hpow) (sub_ne_zero.mpr hq1)

/-- For real `q > 0` with `q ≠ 1`, the `q`-factorial `[m]! = [1][2]⋯[m]` is nonzero. -/
private theorem qFactorial_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (m : ℕ) :
    ∏ j ∈ range m, qBracket q ((j : ℝ) + 1) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [← Nat.cast_succ]
  exact qBracket_natCast_ne_zero hq0 hq1 (Nat.succ_ne_zero j)

/-- For `q ≠ 1` and `m : ℕ`, `[m] = ∑_{j < m} q^j`. -/
private theorem qBracket_natCast_eq_geom_sum {q : ℝ} (hq1 : q ≠ 1) (m : ℕ) :
    qBracket q (m : ℝ) = ∑ j ∈ range m, q ^ j := by
  rw [qBracket, Real.rpow_natCast, geom_sum_eq hq1]

/-- For `q > 0` and `q ≠ 1`, `(q - 1) * [m] = q^m - 1`. -/
private theorem sub_one_mul_qBracket_natCast {q : ℝ} (hq1 : q ≠ 1) (m : ℕ) :
    (q - 1) * qBracket q (m : ℝ) = q ^ m - 1 := by
  rw [qBracket, Real.rpow_natCast]
  field_simp [sub_ne_zero.mpr hq1]

/-- Addition formula for `q`-brackets: `[a + b] = [a] + q^a * [b]` for `q > 0`. -/
private theorem qBracket_add {q : ℝ} (hq0 : 0 < q) (a b : ℝ) :
    qBracket q (a + b) = qBracket q a + q ^ a * qBracket q b := by
  simp only [qBracket, Real.rpow_add hq0]
  ring

/-- `i * (i + 1) / 2` cast to `ℝ` satisfies the triangular recurrence. -/
private theorem cast_tri_succ (i : ℕ) :
    (((i + 1) * (i + 2) / 2 : ℕ) : ℝ) = ((i * (i + 1) / 2 : ℕ) : ℝ) + (i : ℝ) + 1 := by
  have h : (i + 1) * (i + 2) / 2 = i * (i + 1) / 2 + (i + 1) := by
    have h2 : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ two_pos]
  rw [h]
  push_cast
  ring

/-- Telescoping identity: for `q > 0`, `q ≠ 1`, and `N : ℕ`,
`∑_{i=0}^{N} (q - 1)^i q^{i(i+1)/2 - (i+1)N} ([N]! / [N - i]!) = 1`. -/
private theorem sum_qFactorial_telescoping {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (N : ℕ) :
    ∑ i ∈ range (N + 1), (q - 1) ^ i *
        q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) *
        ((∏ j ∈ range N, qBracket q ((j : ℝ) + 1)) /
          ∏ j ∈ range (N - i), qBracket q ((j : ℝ) + 1)) = 1 := by
  let qF (m : ℕ) : ℝ := ∏ j ∈ range m, qBracket q ((j : ℝ) + 1)
  let D (i : ℕ) : ℝ :=
    if i ≤ N then
      (q - 1) ^ i * q ^ (((i * (i - 1) / 2 : ℕ) : ℝ) - ((i * N : ℕ) : ℝ)) *
        (qF N / qF (N - i))
    else 0
  have hstep : ∀ i ∈ range (N + 1),
      (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) *
          (qF N / qF (N - i)) = D i - D (i + 1) := by
    intro i hi
    have hiN : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hlt : i < N
    · have hi1 : i + 1 ≤ N := hlt
      simp only [D, hiN, hi1, ↓reduceIte]
      have hqFne : qF (N - i - 1) ≠ 0 := qFactorial_ne_zero hq0 hq1 (N - i - 1)
      have hqFsplit : qF (N - i) = qF (N - i - 1) * qBracket q ((N - i : ℕ) : ℝ) := by
        have hsub : N - i = (N - i - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        dsimp only [qF]
        rw [prod_range_succ, ← Nat.cast_add_one, ← hsub]
      have hqB : (q - 1) * qBracket q ((N - i : ℕ) : ℝ) = q ^ (N - i) - 1 :=
        sub_one_mul_qBracket_natCast hq1 (N - i)
      have htri : (((i + 1) * (i + 1 - 1) / 2 : ℕ) : ℝ) = ((i * (i + 1) / 2 : ℕ) : ℝ) := by
        rw [Nat.add_sub_cancel, mul_comm]
      have hexp :
          q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) * q ^ (N - i) =
          q ^ (((i * (i - 1) / 2 : ℕ) : ℝ) - ((i * N : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq0]
        congr 1
        have h1 : i * (i + 1) / 2 = i * (i - 1) / 2 + i := by
          cases i with
          | zero => simp
          | succ m =>
            have h2 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
            rw [Nat.add_sub_cancel, mul_comm (m + 1) m, h2, Nat.add_mul_div_left _ _ two_pos]
        rw [h1, Nat.cast_sub hiN]
        push_cast
        ring
      have hqBne : qBracket q ((N - i : ℕ) : ℝ) ≠ 0 :=
        qBracket_natCast_ne_zero hq0 hq1 (by omega)
      rw [htri, show N - (i + 1) = N - i - 1 by omega, hqFsplit, pow_succ]
      calc
        _ = (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) *
              (qF N / (qF (N - i - 1) * qBracket q ((N - i : ℕ) : ℝ))) := rfl
        _ = (q - 1) ^ i * (q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) *
              q ^ (N - i)) * (qF N / (qF (N - i - 1) * qBracket q ((N - i : ℕ) : ℝ))) -
            (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * N : ℕ) : ℝ)) *
              (q ^ (N - i) - 1) * (qF N / (qF (N - i - 1) * qBracket q ((N - i : ℕ) : ℝ))) := by
            ring
        _ = _ := by
            rw [hexp, ← hqB]
            field_simp [hqFne, hqBne]
    · have hiEq : i = N := by omega
      subst hiEq
      have hnot : ¬ (i + 1 ≤ i) := by omega
      simp only [D, le_rfl, hnot, ↓reduceIte, sub_zero]
      congr 2
      congr 1
      have h1 : i * (i + 1) / 2 = i * (i - 1) / 2 + i := by
        cases i with
        | zero => simp
        | succ m =>
          have h2 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
          rw [Nat.add_sub_cancel, mul_comm (m + 1) m, h2, Nat.add_mul_div_left _ _ two_pos]
      rw [h1]
      push_cast
      ring
  have htel := sum_range_sub' D (N + 1)
  have hD0 : D 0 = 1 := by
    have hqFne : qF N ≠ 0 := qFactorial_ne_zero hq0 hq1 N
    simp [D, div_self hqFne]
  have hDN1 : D (N + 1) = 0 := by simp [D]
  rw [sum_congr rfl hstep, htel, hD0, hDN1, sub_zero]

/-- Equivalence of the two closed forms for the inner sum of `φ_r(q, k)` (with `r = m + 1`). -/
private theorem inner_sum_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (m k : ℕ) :
    ∑ i ∈ range (m + 1), q ^ (i * k) *
        (∏ j ∈ range i, qBracket q (((m + 1 : ℕ) : ℝ) - 1 - j)) /
        (∏ j ∈ range (i + 1), qBracket q (((k + (m + 1) : ℕ) : ℝ) - j)) =
      (∏ j ∈ range m, qBracket q ((j : ℝ) + 1)) * q ^ (1 - ((m + 1 : ℕ) : ℝ)) *
        ∑ i ∈ range (m + 1), (q - 1) ^ i *
          q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * m : ℕ) : ℝ)) /
          ((∏ j ∈ range (m - i), qBracket q ((j : ℝ) + 1)) *
            qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
  let L (n : ℕ) : ℝ :=
    ∑ i ∈ range (n + 1), q ^ (i * k) *
      (∏ j ∈ range i, qBracket q (((n + 1 : ℕ) : ℝ) - 1 - j)) /
      (∏ j ∈ range (i + 1), qBracket q (((k + (n + 1) : ℕ) : ℝ) - j))
  let R (n : ℕ) : ℝ :=
    (∏ j ∈ range n, qBracket q ((j : ℝ) + 1)) * q ^ (1 - ((n + 1 : ℕ) : ℝ)) *
      ∑ i ∈ range (n + 1), (q - 1) ^ i *
        q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * n : ℕ) : ℝ)) /
        ((∏ j ∈ range (n - i), qBracket q ((j : ℝ) + 1)) *
          qBracket q ((k + i + 1 : ℕ) : ℝ))
  change L m = R m
  induction m with
  | zero =>
    simp [L, R]
  | succ n ih =>
    have hBne : qBracket q ((k + (n + 2) : ℕ) : ℝ) ≠ 0 :=
      qBracket_natCast_ne_zero hq0 hq1 (by omega)
    -- Recurrence for L: `[k + n + 2] * L (n + 1) - q^k * [n + 1] * L n = 1`.
    have hL : qBracket q ((k + (n + 2) : ℕ) : ℝ) * L (n + 1) -
        q ^ k * qBracket q ((n + 1 : ℕ) : ℝ) * L n = 1 := by
      dsimp only [L]
      rw [sum_range_succ' _ (n + 1), mul_add, mul_sum, mul_sum]
      have h0 : qBracket q ((k + (n + 2) : ℕ) : ℝ) *
          (q ^ (0 * k) * (∏ j ∈ range 0, qBracket q (((n + 2 : ℕ) : ℝ) - 1 - j)) /
            ∏ j ∈ range 1, qBracket q (((k + (n + 2) : ℕ) : ℝ) - j)) = 1 := by
        simp only [zero_mul, pow_zero, prod_range_zero, prod_range_one, Nat.cast_zero, sub_zero,
          one_mul, one_div]
        exact mul_inv_cancel₀ hBne
      rw [h0]
      suffices hcancel :
          ∑ i ∈ range (n + 1), qBracket q ((k + (n + 2) : ℕ) : ℝ) *
              (q ^ ((i + 1) * k) *
                (∏ j ∈ range (i + 1), qBracket q (((n + 2 : ℕ) : ℝ) - 1 - j)) /
                ∏ j ∈ range (i + 2), qBracket q (((k + (n + 2) : ℕ) : ℝ) - j)) =
          ∑ i ∈ range (n + 1), q ^ k * qBracket q ((n + 1 : ℕ) : ℝ) *
              (q ^ (i * k) *
                (∏ j ∈ range i, qBracket q (((n + 1 : ℕ) : ℝ) - 1 - j)) /
                ∏ j ∈ range (i + 1), qBracket q (((k + (n + 1) : ℕ) : ℝ) - j)) by
        rw [hcancel]; ring
      refine sum_congr rfl fun i _ => ?_
      have hnum : ∏ j ∈ range (i + 1), qBracket q (((n + 2 : ℕ) : ℝ) - 1 - j) =
          qBracket q ((n + 1 : ℕ) : ℝ) *
            ∏ j ∈ range i, qBracket q (((n + 1 : ℕ) : ℝ) - 1 - j) := by
        rw [prod_range_succ', mul_comm]
        congr 1
        · congr 1; push_cast; ring
        · refine prod_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
      have hden : ∏ j ∈ range (i + 2), qBracket q (((k + (n + 2) : ℕ) : ℝ) - j) =
          qBracket q ((k + (n + 2) : ℕ) : ℝ) *
            ∏ j ∈ range (i + 1), qBracket q (((k + (n + 1) : ℕ) : ℝ) - j) := by
        rw [prod_range_succ', mul_comm]
        congr 1
        · simp
        · refine prod_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
      rw [hnum, hden, add_mul, one_mul, pow_add]
      field_simp [hBne]
    -- Recurrence for R: `[k + n + 2] * R (n + 1) - q^k * [n + 1] * R n = 1`.
    have hR : qBracket q ((k + (n + 2) : ℕ) : ℝ) * R (n + 1) -
        q ^ k * qBracket q ((n + 1 : ℕ) : ℝ) * R n = 1 := by
      let qF (m : ℕ) : ℝ := ∏ j ∈ range m, qBracket q ((j : ℝ) + 1)
      have hqFsplit : qF (n + 1) = qF n * qBracket q ((n + 1 : ℕ) : ℝ) := by
        dsimp only [qF]
        rw [prod_range_succ, Nat.cast_succ]
      have hR1 : qBracket q ((k + (n + 2) : ℕ) : ℝ) * R (n + 1) =
          ∑ i ∈ range (n + 2), (q - 1) ^ i *
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
            (qF (n + 1) / qF (n + 1 - i)) *
            (qBracket q ((k + (n + 2) : ℕ) : ℝ) / qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
        dsimp only [R, qF]
        rw [mul_assoc, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hexp : q ^ (1 - ((n + 2 : ℕ) : ℝ)) *
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * (n + 1) : ℕ) : ℝ)) =
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hq0]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring
      have hR0 : q ^ k * qBracket q ((n + 1 : ℕ) : ℝ) * R n =
          ∑ i ∈ range (n + 1), (q - 1) ^ i *
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
            (qF (n + 1) / qF (n + 1 - i)) *
            (q ^ (k + i + 1) * qBracket q ((n + 1 - i : ℕ) : ℝ) /
              qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
        dsimp only [R]
        rw [show q ^ k * qBracket q ((n + 1 : ℕ) : ℝ) *
            (qF n * q ^ (1 - ((n + 1 : ℕ) : ℝ)) *
              ∑ i ∈ range (n + 1), (q - 1) ^ i *
                q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * n : ℕ) : ℝ)) /
                (qF (n - i) * qBracket q ((k + i + 1 : ℕ) : ℝ))) =
            ∑ i ∈ range (n + 1), (q ^ k * (qF n * qBracket q ((n + 1 : ℕ) : ℝ)) *
              q ^ (1 - ((n + 1 : ℕ) : ℝ))) *
              ((q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * n : ℕ) : ℝ)) /
                (qF (n - i) * qBracket q ((k + i + 1 : ℕ) : ℝ))) by
          rw [← mul_sum]; ring]
        refine sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hqFsub : qF (n + 1 - i) = qF (n - i) * qBracket q ((n + 1 - i : ℕ) : ℝ) := by
          have hsub : n + 1 - i = (n - i) + 1 := by omega
          conv_lhs => rw [hsub]
          dsimp only [qF]
          rw [prod_range_succ, ← Nat.cast_add_one, ← hsub]
        have hexp : q ^ k * q ^ (1 - ((n + 1 : ℕ) : ℝ)) *
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * n : ℕ) : ℝ)) =
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
              q ^ (k + i + 1) := by
          rw [← Real.rpow_natCast q k, ← Real.rpow_natCast q (k + i + 1),
            ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          congr 1
          push_cast
          ring
        have hqFne : qF (n - i) ≠ 0 := qFactorial_ne_zero hq0 hq1 (n - i)
        have hqB1 : qBracket q ((n + 1 - i : ℕ) : ℝ) ≠ 0 :=
          qBracket_natCast_ne_zero hq0 hq1 (by omega)
        have hqB2 : qBracket q ((k + i + 1 : ℕ) : ℝ) ≠ 0 :=
          qBracket_natCast_ne_zero hq0 hq1 (by omega)
        rw [← hqFsplit, hqFsub]
        calc
          _ = (q ^ k * q ^ (1 - ((n + 1 : ℕ) : ℝ)) *
                q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * n : ℕ) : ℝ))) *
              (q - 1) ^ i * qF (n + 1) / (qF (n - i) * qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
            ring
          _ = _ := by
            rw [hexp]
            field_simp [hqFne, hqB1, hqB2]
      rw [hR1, hR0, sum_range_succ _ (n + 1), add_sub_right_comm, ← sum_sub_distrib]
      have hterm : ∀ i ∈ range (n + 1),
          (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
              (qF (n + 1) / qF (n + 1 - i)) *
              (qBracket q ((k + (n + 2) : ℕ) : ℝ) / qBracket q ((k + i + 1 : ℕ) : ℝ)) -
          (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
              (qF (n + 1) / qF (n + 1 - i)) *
              (q ^ (k + i + 1) * qBracket q ((n + 1 - i : ℕ) : ℝ) /
                qBracket q ((k + i + 1 : ℕ) : ℝ)) =
          (q - 1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - (((i + 1) * (n + 1) : ℕ) : ℝ)) *
              (qF (n + 1) / qF (n + 1 - i)) := by
        intro i hi
        have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hadd : qBracket q ((k + (n + 2) : ℕ) : ℝ) =
            qBracket q ((k + i + 1 : ℕ) : ℝ) +
              q ^ (k + i + 1) * qBracket q ((n + 1 - i : ℕ) : ℝ) := by
          have hsum : ((k + (n + 2) : ℕ) : ℝ) =
              ((k + i + 1 : ℕ) : ℝ) + ((n + 1 - i : ℕ) : ℝ) := by
            rw [← Nat.cast_add]
            congr 1
            omega
          rw [hsum, qBracket_add hq0, Real.rpow_natCast]
        have hqBne : qBracket q ((k + i + 1 : ℕ) : ℝ) ≠ 0 :=
          qBracket_natCast_ne_zero hq0 hq1 (by omega)
        rw [← mul_sub, ← sub_div, hadd, add_sub_cancel_right, div_self hqBne, mul_one]
      have hlast : qBracket q ((k + (n + 2) : ℕ) : ℝ) /
          qBracket q ((k + (n + 1) + 1 : ℕ) : ℝ) = 1 := by
        rw [show k + (n + 1) + 1 = k + (n + 2) by omega, div_self hBne]
      rw [sum_congr rfl hterm, hlast, mul_one, ← sum_range_succ _ (n + 1)]
      exact sum_qFactorial_telescoping hq0 hq1 (n + 1)
    rw [ih] at hL
    have heq : qBracket q ((k + (n + 2) : ℕ) : ℝ) * L (n + 1) =
        qBracket q ((k + (n + 2) : ℕ) : ℝ) * R (n + 1) := by linarith
    exact mul_left_cancel₀ hBne heq

/-- The two closed forms of `φ_r(q, k)` agree for every `r ≥ 1` and `k : ℕ`. -/
private theorem phi_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) =
      (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        (∏ j ∈ range (r - 1), qBracket q ((j : ℝ) + 1)) * q ^ (1 - (r : ℝ)) *
        ∑ i ∈ range r, (q - 1) ^ i *
          q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * (r - 1) : ℕ) : ℝ)) /
          ((∏ j ∈ range (r - 1 - i), qBracket q ((j : ℝ) + 1)) *
            qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, inner_sum_eq hq0 hq1 m k]
  ring

/-- The explicit polynomial interpolating `q^{k(k-1)/2} ∑_{i<N} q^{ir} [i]_k` at `q^N`. -/
private noncomputable def fallingInterpPoly (q : ℝ) (r k : ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) *
    (Polynomial.C (((q - 1) ^ (k + 1))⁻¹) *
      ((∏ j ∈ range k, (Polynomial.X - Polynomial.C (q ^ (j + 1)))) *
        ∑ ℓ ∈ range r, Polynomial.C (q ^ (ℓ * k) *
          (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
          Polynomial.X ^ (r - ℓ - 1)))

private theorem fallingInterpPoly_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ}
    (hr : 0 < r) (k N : ℕ) :
    (fallingInterpPoly q r k).eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [sum_qpow_mul_qFalling q hq0 hq1 r k N hr]
  have hB : (∑ ℓ ∈ range r, Polynomial.C (q ^ (ℓ * k) *
      (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
      Polynomial.X ^ (r - ℓ - 1)).eval (q ^ N) =
      ∑ ℓ ∈ range r, (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
        (q ^ N) ^ (r - ℓ - 1) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow]
  have hEval : (fallingInterpPoly q r k).eval (q ^ N) =
      ((q ^ N - 1) * ∏ j ∈ range k, ((q ^ N : ℝ) - q ^ (j + 1))) *
        ((((q - 1) ^ (k + 1))⁻¹) *
          ∑ ℓ ∈ range r,
            (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
              ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
            (q ^ N) ^ (r - ℓ - 1)) := by
    simp only [fallingInterpPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, hB]
    ring
  rw [hEval]
  have hfactor (j : ℕ) : qBracket q ((N : ℝ) - j) = (q ^ N - q ^ j) / (q ^ j * (q - 1)) := by
    rw [qBracket, Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_natCast]
    field_simp [pow_ne_zero j hq0.ne', hq1']
  have hden : (∏ j ∈ range (k + 1), q ^ j) * (q - 1) ^ (k + 1) =
      ∏ j ∈ range (k + 1), (q ^ j * (q - 1)) := by
    rw [prod_mul_distrib, prod_const, card_range]
  have hfall : ∏ j ∈ range (k + 1), qBracket q ((N : ℝ) - j) =
      (∏ j ∈ range (k + 1), ((q ^ N : ℝ) - q ^ j)) /
        ((∏ j ∈ range (k + 1), q ^ j) * (q - 1) ^ (k + 1)) := by
    rw [hden, ← prod_div_distrib]
    exact prod_congr rfl fun j _ => hfactor j
  have hprod : ∏ j ∈ range (k + 1), q ^ j = q ^ (k * (k - 1) / 2) * q ^ k := by
    rw [prod_range_succ, prod_pow_eq_pow_sum, sum_range_id]
  have hfull : (q ^ N - 1) * ∏ j ∈ range k, ((q ^ N : ℝ) - q ^ (j + 1)) =
      ∏ j ∈ range (k + 1), ((q ^ N : ℝ) - q ^ j) := by
    rw [prod_range_succ', pow_zero, mul_comm]
  have hSB : (∑ ℓ ∈ range r, q ^ ((r - ℓ - 1) * N + (ℓ + 1) * k) *
      (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) =
      q ^ k * ∑ ℓ ∈ range r,
        (q ^ (ℓ * k) * (∏ j ∈ range ℓ, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
        (q ^ N) ^ (r - ℓ - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hden0 : ∏ j ∈ range (ℓ + 1), qBracket q (((k + r : ℕ) : ℝ) - j) ≠ 0 := by
      have hℓ' : ℓ < r := mem_range.mp hℓ
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      have hj' : j < ℓ + 1 := mem_range.mp hj
      have hjr : j < k + r := by omega
      rw [← Nat.cast_sub hjr.le]
      exact qBracket_natCast_ne_zero hq0 hq1 (by omega)
    rw [pow_add, pow_mul' q (r - ℓ - 1) N, add_mul, one_mul, pow_add]
    field_simp [hden0]
  rw [hfall, hprod, hfull, hSB]
  field_simp [pow_ne_zero (k + 1) hq1', pow_ne_zero k hq0.ne',
    pow_ne_zero (k * (k - 1) / 2) hq0.ne']

/-- Polynomial whose evaluation at `q^N` is `∑_{i<N} q^{ir} [i]^n`, built from Theorem 2.3. -/
private noncomputable def powerSumPoly (q : ℝ) (r n : ℕ) : Polynomial ℝ :=
  Polynomial.C (((q - 1) ^ n)⁻¹) *
    ∑ j ∈ range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
        (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ)))) *
      (Polynomial.X ^ (j + r) - Polynomial.C 1)

private theorem powerSumPoly_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 0 < r)
    (n N : ℕ) :
    (powerSumPoly q r n).eval (q ^ N) = ∑ i ∈ range N, q ^ (r * i) * qBracket q i ^ n := by
  let S (m : ℕ) (x : ℝ) : ℝ :=
    ((q - 1) ^ m)⁻¹ * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) *
      (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ))) * q ^ ((j : ℝ) * x)
  have hS : IsCarlitzTypeWith q S fun j => 1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ)) :=
    fun _ _ => rfl
  rw [sum_qpow_mul_qBracket_pow q hq0 hq1 r n N hr S hS]
  have hsum : (∑ j ∈ range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
        (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ)))) *
      (Polynomial.X ^ (j + r) - Polynomial.C 1)).eval (q ^ N) =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
        (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ))) * ((q ^ N) ^ (j + r) - 1) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow]
  simp only [powerSumPoly, Polynomial.eval_mul, Polynomial.eval_C, hsum, S]
  rw [mul_left_comm (q ^ (r * N)), ← mul_sub]
  congr 1
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_zero, Real.rpow_zero, mul_one]
  have hpow : q ^ (r * N) * q ^ ((j : ℝ) * (N : ℝ)) = (q ^ N) ^ (j + r) := by
    rw [← Nat.cast_mul, Real.rpow_natCast, ← pow_add, ← pow_mul]
    congr 1
    ring
  linear_combination (-((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
    (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ))))) * hpow

private theorem tendsto_powerSumPoly_div_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {r : ℕ} (hr : 0 < r) (n : ℕ) :
    Tendsto (fun x : ℝ => (powerSumPoly q r n).eval (q ^ x) / qBracket q x) (𝓝[≠] 0)
      (𝓝 (extendedCarlitzBetaPoly q r n 0)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  let G (x : ℝ) : ℝ :=
    ((q - 1) ^ n)⁻¹ * ∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
        (1 / qBracket q ((j + r : ℕ) : ℝ)) * ∑ t ∈ range (j + r), (q ^ x) ^ t
  have heq :
      (fun x : ℝ => (powerSumPoly q r n).eval (q ^ x) / qBracket q x) =ᶠ[𝓝[≠] 0] G := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have hqx1 : q ^ x ≠ 1 := by
      intro h
      have h0 : q ^ x = q ^ (0 : ℝ) := by simpa using h
      exact hx0 ((Real.rpow_right_inj hq0 hq1).mp h0)
    have hqx1' : q ^ x - 1 ≠ 0 := sub_ne_zero.mpr hqx1
    have hsum : (∑ j ∈ range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
          (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ)))) *
        (Polynomial.X ^ (j + r) - Polynomial.C 1)).eval (q ^ x) =
        ∑ j ∈ range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
          (1 / ((q - 1) * qBracket q ((j + r : ℕ) : ℝ))) * ((q ^ x) ^ (j + r) - 1) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow]
    simp only [powerSumPoly, Polynomial.eval_mul, Polynomial.eval_C, hsum, G]
    rw [qBracket, div_div_eq_mul_div, mul_comm, mul_left_comm (q - 1), mul_div_assoc]
    congr 1
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hgeom : (q ^ x) ^ (j + r) - 1 = (q ^ x - 1) * ∑ t ∈ range (j + r), (q ^ x) ^ t := by
      rw [mul_comm, geom_sum_mul]
    rw [hgeom]
    field_simp [hq1', hqx1']
  have hqx : Tendsto (fun x : ℝ => q ^ x) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuous_const_rpow hq0.ne').tendsto (0 : ℝ)
  have hG : Tendsto G (𝓝 0) (𝓝 (G 0)) := by
    dsimp only [G]
    refine tendsto_const_nhds.mul (tendsto_finsetSum (range (n + 1)) fun j _ => ?_)
    refine tendsto_const_nhds.mul (tendsto_finsetSum (range (j + r)) fun t _ => ?_)
    simpa using hqx.pow t
  have hG0 : G 0 = extendedCarlitzBetaPoly q r n 0 := by
    rw [(extendedCarlitzBetaPoly_closed_forms q hq0 hq1 r).1 n 0]
    dsimp only [G]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have hjr : j + r ≠ 0 := by omega
    simp only [Real.rpow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, mul_zero,
      ite_eq_right hjr]
    ring
  rw [hG0] at hG
  exact (tendsto_nhdsWithin_of_tendsto_nhds hG).congr' heq.symm

/-- Explicit Carlitz `q`-Stirling numbers of the second kind, polynomial in `q`. -/
private noncomputable def qStirlingSecond (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 =>
    qStirlingSecond q m k + (∑ j ∈ range (k + 1), q ^ j) * qStirlingSecond q m (k + 1)

private theorem qStirlingSecond_eq_zero_of_lt (q : ℝ) {m k : ℕ} (h : m < k) :
    qStirlingSecond q m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [qStirlingSecond]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qStirlingSecond]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private theorem continuous_qStirlingSecond (m k : ℕ) :
    Continuous (fun q : ℝ => qStirlingSecond q m k) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa [qStirlingSecond] using continuous_const
    | succ k => simpa [qStirlingSecond] using continuous_const
  | succ m ih =>
    cases k with
    | zero => simpa [qStirlingSecond] using continuous_const
    | succ k =>
      simp only [qStirlingSecond]
      have hgeom : Continuous (fun q : ℝ => ∑ j ∈ range (k + 1), q ^ j) :=
        continuous_iff_continuousAt.mpr fun x =>
          tendsto_finsetSum (range (k + 1)) fun j _ => (continuous_pow j).continuousAt
      exact (ih k).add (hgeom.mul (ih (k + 1)))

private theorem qStirlingSecond_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (m : ℕ) (x : ℝ) :
    qBracket q x ^ m = ∑ k ∈ range (m + 1),
      q ^ (k * (k - 1) / 2) * qStirlingSecond q m k * ∏ j ∈ range k, qBracket q (x - j) := by
  induction m with
  | zero => simp [qStirlingSecond]
  | succ m ih =>
    rw [pow_succ, ih, sum_mul]
    have hsplit : ∀ k ∈ range (m + 1),
        q ^ (k * (k - 1) / 2) * qStirlingSecond q m k *
            (∏ j ∈ range k, qBracket q (x - j)) * qBracket q x =
          q ^ (k * (k - 1) / 2) * (qBracket q (k : ℝ) * qStirlingSecond q m k) *
            (∏ j ∈ range k, qBracket q (x - j)) +
          q ^ ((k + 1) * k / 2) * qStirlingSecond q m k *
            (∏ j ∈ range (k + 1), qBracket q (x - j)) := by
      intro k _
      have hadd : qBracket q x = qBracket q (k : ℝ) + q ^ k * qBracket q (x - k) := by
        have h := qBracket_add hq0 (k : ℝ) (x - k)
        rw [add_sub_cancel, Real.rpow_natCast] at h
        exact h
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ t =>
          have h2 : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
          rw [Nat.add_sub_cancel, h2, Nat.add_mul_div_left _ _ two_pos]
      rw [hadd, prod_range_succ, htri, pow_add]
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hfirst : ∑ k ∈ range (m + 1),
        q ^ (k * (k - 1) / 2) * (qBracket q (k : ℝ) * qStirlingSecond q m k) *
          (∏ j ∈ range k, qBracket q (x - j)) =
        ∑ k ∈ range (m + 1),
          q ^ ((k + 1) * k / 2) *
            ((∑ j ∈ range (k + 1), q ^ j) * qStirlingSecond q m (k + 1)) *
            (∏ j ∈ range (k + 1), qBracket q (x - j)) := by
      rw [sum_range_succ' _ m, sum_range_succ _ m]
      simp only [Nat.cast_zero, qBracket_zero, zero_mul, mul_zero, add_zero,
        qStirlingSecond_eq_zero_of_lt q (Nat.lt_succ_self m)]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel, qBracket_natCast_eq_geom_sum hq1 (k + 1)]
    rw [hfirst, ← sum_add_distrib, sum_range_succ' _ (m + 1)]
    simp only [qStirlingSecond, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel]
    ring

/-- The limit of `extendedCarlitzBetaPoly q r n 0` as `q → 1⁻` exists for `r ≥ 1` and `n`. -/
private theorem exists_tendsto_extendedCarlitzBeta (r n : ℕ) (hr : 0 < r)
    (hspec : ∀ (q : ℝ), 0 < q → q ≠ 1 →
      extendedCarlitzBetaPoly q r n 0 = ∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
          qStirlingSecond q n k) :
    ∃ L : ℝ, Tendsto (fun q : ℝ => extendedCarlitzBetaPoly q r n 0) (𝓝[<] 1) (𝓝 L) := by
  let gSum (m : ℕ) (q : ℝ) : ℝ := ∑ j ∈ range m, q ^ j
  let F (q : ℝ) : ℝ := ∑ k ∈ range (n + 1),
    (-1 : ℝ) ^ k * (∏ j ∈ range k, gSum (j + 1) q) *
      (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, gSum (r - 1 - j) q) /
        ∏ j ∈ range (i + 1), gSum (k + r - j) q) *
      qStirlingSecond q n k
  have hcont : ContinuousAt F 1 := by
    have hgCont (m : ℕ) : ContinuousAt (gSum m) 1 :=
      tendsto_finsetSum (range m) fun t _ => (continuous_pow t).continuousAt
    have hgProdCont (s : Finset ℕ) (f : ℕ → ℕ) :
        ContinuousAt (fun q : ℝ => ∏ j ∈ s, gSum (f j) q) 1 :=
      tendsto_finsetProd s fun j _ => hgCont (f j)
    dsimp only [F]
    refine tendsto_finsetSum (range (n + 1)) fun k _ => ContinuousAt.mul ?_
      (continuous_qStirlingSecond n k).continuousAt
    refine ContinuousAt.mul ?_ ?_
    · exact continuousAt_const.mul (hgProdCont (range k) (fun j => j + 1))
    · refine tendsto_finsetSum (range r) fun i hi => ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_pow (i * k)).continuousAt.mul
          (hgProdCont (range i) (fun j => r - 1 - j))
      · exact hgProdCont (range (i + 1)) (fun j => k + r - j)
      · refine prod_ne_zero_iff.mpr fun j hj => ?_
        have hi' : i < r := mem_range.mp hi
        have hj' : j < i + 1 := mem_range.mp hj
        simp only [gSum, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
        exact Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun q : ℝ => extendedCarlitzBetaPoly q r n 0) =ᶠ[𝓝[<] 1] F := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with q hq
    have hq0 : 0 < q := hq.1
    have hq1 : q ≠ 1 := ne_of_lt hq.2
    rw [hspec q hq0 hq1]
    dsimp only [F, gSum]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    congr 1
    · congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [← Nat.cast_succ, qBracket_natCast_eq_geom_sum hq1 (j + 1)]
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i < r := mem_range.mp hi
      congr 1
      · congr 1
        refine prod_congr rfl fun j hj => ?_
        have hj' : j < i := mem_range.mp hj
        have hcast : (r : ℝ) - 1 - (j : ℝ) = ((r - 1 - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hr, Nat.cast_one]
        rw [hcast, qBracket_natCast_eq_geom_sum hq1 (r - 1 - j)]
      · refine prod_congr rfl fun j hj => ?_
        have hj' : j < i + 1 := mem_range.mp hj
        have hcast : ((k + r : ℕ) : ℝ) - (j : ℝ) = ((k + r - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hcast, qBracket_natCast_eq_geom_sum hq1 (k + r - j)]
  exact ⟨F 1, (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr' heq.symm⟩

/-- Summability of `q^{ak} [k]^m` for `0 < q < 1` and `a ≥ 1`. -/
private theorem summable_qpow_mul_qBracket_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a m : ℕ) (ha : 0 < a) :
    Summable fun k : ℕ => q ^ (a * k) * qBracket q (k : ℝ) ^ m := by
  have hqa0 : (0 : ℝ) ≤ q ^ a := pow_nonneg hq0.le a
  have hqa1 : q ^ a < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hgeo : Summable fun k : ℕ => (1 / (1 - q)) ^ m * (q ^ a) ^ k :=
    Summable.mul_left _ (summable_geometric_of_lt_one hqa0 hqa1)
  have hqBnn (k : ℕ) : 0 ≤ qBracket q (k : ℝ) := by
    have hpos : 0 < 1 - q := sub_pos.mpr hq1
    have heq : qBracket q (k : ℝ) = (1 - q ^ k) / (1 - q) := by
      rw [qBracket, Real.rpow_natCast]
      field_simp [sub_ne_zero.mpr (ne_of_lt hq1), hpos.ne']
      ring
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) hpos.le
  have hqBle (k : ℕ) : qBracket q (k : ℝ) ≤ 1 / (1 - q) := by
    have hpos : 0 < 1 - q := sub_pos.mpr hq1
    have heq : qBracket q (k : ℝ) = (1 - q ^ k) / (1 - q) := by
      rw [qBracket, Real.rpow_natCast]
      field_simp [sub_ne_zero.mpr (ne_of_lt hq1), hpos.ne']
      ring
    rw [heq, div_le_div_iff_of_pos_right hpos]
    linarith [pow_nonneg hq0.le k]
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hq0.le _)
    (pow_nonneg (hqBnn k) _)) (fun k => ?_) hgeo
  calc q ^ (a * k) * qBracket q (k : ℝ) ^ m
      ≤ q ^ (a * k) * (1 / (1 - q)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hqBnn k) (hqBle k) m) (pow_nonneg hq0.le _)
    _ = (1 / (1 - q)) ^ m * (q ^ a) ^ k := by rw [pow_mul]; ring

end CarlitzTypeQPolynomialsComplete

open CarlitzTypeQPolynomialsComplete in
/-- **Second closed form of a limit of $q$-interpolated falling-factorial sums.** Let $q > 0$
with $q \ne 1$, let $[x] = (q^x - 1)/(q - 1)$, write $[x]_m = [x][x-1]\cdots[x-m+1]$ and
$[m]! = [1][2]\cdots[m]$ (both equal to $1$ when $m = 0$), and let $r \ge 1$ and $k$ be natural
numbers. Let $P$ be a real polynomial such that
$$P(q^N) = q^{k(k-1)/2} \sum_{i=0}^{N-1} q^{ir} [i]_k$$
for every integer $N \ge 1$. Then, as $x \to 0$ through real numbers $x \ne 0$, $P(q^x)/[x]$
tends to
$$g_r(q, k) = (-1)^k [k]! \, [r-1]! \, q^{1-r} \sum_{i=0}^{r-1}
\frac{(q-1)^i \, q^{i(i+1)/2 - i(r-1)}}{[r-1-i]! \, [k+i+1]}.$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Proposition 2.17
(`integers-2026-A85-prop-2-17`). -/
public theorem tendsto_qInterpolant_div_qBracket' (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r k : ℕ) (hr : 0 < r) (P : Polynomial ℝ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (q ^ N) = q ^ (k * (k - 1) / 2) *
      ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j)) :
    Tendsto (fun x : ℝ => P.eval (q ^ x) / qBracket q x) (𝓝[≠] 0)
      (𝓝 ((-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        (∏ j ∈ range (r - 1), qBracket q ((j : ℝ) + 1)) * q ^ (1 - (r : ℝ)) *
        ∑ i ∈ range r, (q - 1) ^ i *
          q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * (r - 1) : ℕ) : ℝ)) /
            ((∏ j ∈ range (r - 1 - i), qBracket q ((j : ℝ) + 1)) *
              qBracket q ((k + i + 1 : ℕ) : ℝ)))) := by
  rw [← phi_eq hq0 hq1 hr k]
  exact tendsto_qInterpolant_div_qBracket q hq0 hq1 r k hr P hP

open CarlitzTypeQPolynomialsComplete in
/-- **Extended Carlitz $q$-Bernoulli numbers via $q$-Stirling numbers.** Let $q > 0$ with
$q \ne 1$ be real, write $[x] = (q^x - 1)/(q - 1)$ for real $x$, $[x]_m = [x][x-1] \cdots [x-m+1]$
(with $[x]_0 = 1$) and $[m]! = [1][2] \cdots [m]$ (with $[0]! = 1$), and let $\beta_n^{(r)}(x)$
be the extended Carlitz $q$-Bernoulli polynomials, with numbers $\beta_n^{(r)} = \beta_n^{(r)}(0)$.
Let $r \ge 1$ and $n$ be natural numbers, and let $S(m, k)$ be real numbers such that
$[x]^m = \sum_{k=0}^{m} q^{k(k-1)/2} S(m, k) [x]_k$ for every natural number $m$ and every real
$x$ (the defining identity of Carlitz's $q$-Stirling numbers of the second kind). For natural $k$
put $\varphi_r(q, k) = (-1)^k [k]! \sum_{i=0}^{r-1} q^{ik} [r-1]_i / [k+r]_{i+1}$. Then
$$\beta_n^{(r)} = \sum_{k=0}^{n} \varphi_r(q, k) S(n, k),$$
and for every natural number $k$,
$$
\varphi_r(q, k) = (-1)^k [k]! \, [r-1]! \, q^{1-r} \sum_{i=0}^{r-1}
\frac{(q-1)^i q^{i(i+1)/2 - i(r-1)}}{[r-1-i]! \, [k+i+1]}.
$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.13
(`integers-2026-A85-thm-2-13`). -/
public theorem extendedCarlitzBeta_eq_sum_qStirling (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r n : ℕ) (hr : 0 < r) (S : ℕ → ℕ → ℝ)
    (hS : ∀ (m : ℕ) (x : ℝ), qBracket q x ^ m = ∑ k ∈ range (m + 1),
      q ^ (k * (k - 1) / 2) * S m k * ∏ j ∈ range k, qBracket q (x - j)) :
    extendedCarlitzBetaPoly q r n 0 = ∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * S n k ∧
      ∀ k : ℕ, (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) =
        (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          (∏ j ∈ range (r - 1), qBracket q ((j : ℝ) + 1)) * q ^ (1 - (r : ℝ)) *
          ∑ i ∈ range r, (q - 1) ^ i *
            q ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * (r - 1) : ℕ) : ℝ)) /
              ((∏ j ∈ range (r - 1 - i), qBracket q ((j : ℝ) + 1)) *
                qBracket q ((k + i + 1 : ℕ) : ℝ)) := by
  refine ⟨?_, fun k => phi_eq hq0 hq1 hr k⟩
  let P : Polynomial ℝ := ∑ k ∈ range (n + 1), Polynomial.C (S n k) * fallingInterpPoly q r k
  have hPeq : P = powerSumPoly q r n := by
    have hinf : (Set.range (fun N : ℕ => (q : ℝ) ^ (N + 1))).Infinite :=
      Set.infinite_range_of_injective ((pow_right_injective₀ hq0 hq1).comp Nat.succ_injective)
    have hsub : Set.range (fun N : ℕ => (q : ℝ) ^ (N + 1)) ⊆
        {x | P.eval x = (powerSumPoly q r n).eval x} := by
      rintro y ⟨N, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [powerSumPoly_eval hq0 hq1 hr n (N + 1)]
      have hPeval : P.eval (q ^ (N + 1)) = ∑ k ∈ range (n + 1),
          S n k * (fallingInterpPoly q r k).eval (q ^ (N + 1)) := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine sum_congr rfl fun k _ => ?_
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul]
      rw [hPeval]
      calc ∑ k ∈ range (n + 1), S n k * (fallingInterpPoly q r k).eval (q ^ (N + 1))
          = ∑ k ∈ range (n + 1), S n k * (q ^ (k * (k - 1) / 2) *
              ∑ i ∈ range (N + 1), q ^ (i * r) *
                ∏ j ∈ range k, qBracket q ((i : ℝ) - j)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [fallingInterpPoly_eval hq0 hq1 hr k (N + 1)]
        _ = ∑ i ∈ range (N + 1), q ^ (r * i) * ∑ k ∈ range (n + 1),
              q ^ (k * (k - 1) / 2) * S n k * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            refine sum_congr rfl fun k _ => ?_
            rw [mul_comm r i]
            ring
        _ = ∑ i ∈ range (N + 1), q ^ (r * i) * qBracket q i ^ n := by
            refine sum_congr rfl fun i _ => ?_
            rw [← hS n (i : ℝ)]
    exact Polynomial.eq_of_infinite_eval_eq P (powerSumPoly q r n) (hinf.mono hsub)
  have hlim1 : Tendsto (fun x : ℝ => P.eval (q ^ x) / qBracket q x) (𝓝[≠] 0)
      (𝓝 (extendedCarlitzBetaPoly q r n 0)) := by
    rw [hPeq]
    exact tendsto_powerSumPoly_div_qBracket hq0 hq1 hr n
  have hlim2 : Tendsto (fun x : ℝ => P.eval (q ^ x) / qBracket q x) (𝓝[≠] 0)
      (𝓝 (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          (∑ i ∈ range r, q ^ (i * k) * (∏ j ∈ range i, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (i + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) * S n k)) := by
    have heq : (fun x : ℝ => P.eval (q ^ x) / qBracket q x) =
        fun x : ℝ => ∑ k ∈ range (n + 1),
          ((fallingInterpPoly q r k).eval (q ^ x) / qBracket q x) * S n k := by
      funext x
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum, sum_div]
      refine sum_congr rfl fun k _ => ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul]
      ring
    rw [heq]
    refine tendsto_finsetSum (range (n + 1)) fun k _ => ?_
    have hk := tendsto_qInterpolant_div_qBracket q hq0 hq1 r k hr (fallingInterpPoly q r k)
      (fun N _ => fallingInterpPoly_eval hq0 hq1 hr k N)
    exact hk.mul_const (S n k)
  exact tendsto_nhds_unique hlim1 hlim2

open CarlitzTypeQPolynomialsComplete in
/-- **Bernoulli numbers as a limit as $q \to 1^-$.** Let $r \ge 1$ and $n \ge 1$ be integers and,
for real $q$ and $x$, write $[x] = (q^x - 1)/(q - 1)$. Then, as $q$ tends to $1$ from below,
$$\sum_{k=0}^{\infty} \left(r q^{rk} - (n + r) q^{(r+1)k}\right) [k]^{n-1} \to B_n,$$
where $B_n$ is the $n$-th Bernoulli number, with the convention $B_1 = -1/2$.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Corollary 2.12
(`integers-2026-A85-cor-2-12`). -/
public theorem tendsto_tsum_qBracket_bernoulli (r n : ℕ) (hr : 0 < r) (hn : 0 < n) :
    Tendsto (fun q : ℝ => ∑' k : ℕ,
        ((r : ℝ) * q ^ (r * k) - ((n : ℝ) + r) * q ^ ((r + 1) * k)) * qBracket q k ^ (n - 1))
      (𝓝[<] 1) (𝓝 (bernoulli n : ℝ)) := by
  -- First show `extendedCarlitzBetaPoly q r m 0 → bernoulli m` as `q → 1⁻` for every `m`.
  have hex : ∀ m : ℕ, ∃ L : ℝ,
      Tendsto (fun q : ℝ => extendedCarlitzBetaPoly q r m 0) (𝓝[<] 1) (𝓝 L) := fun m =>
    exists_tendsto_extendedCarlitzBeta r m hr fun q hq0 hq1 =>
      (extendedCarlitzBeta_eq_sum_qStirling q hq0 hq1 r m hr (qStirlingSecond q)
        (qStirlingSecond_spec hq0 hq1)).1
  choose L hL using hex
  have hL_eq : ∀ m : ℕ, L m = (bernoulli m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        have h0 : (fun q : ℝ => extendedCarlitzBetaPoly q r 0 0) =ᶠ[𝓝[<] 1]
            fun q : ℝ => (r : ℝ) / ∑ j ∈ range r, q ^ j := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
          have hq1 : q ≠ 1 := ne_of_lt hq.2
          rw [(extendedCarlitzBetaPoly_closed_forms q hq.1 hq1 r).1 0 0]
          simp [hr.ne', qBracket_natCast_eq_geom_sum hq1 r]
        have hlim0 :
            Tendsto (fun q : ℝ => (r : ℝ) / ∑ j ∈ range r, q ^ j) (𝓝[<] 1) (𝓝 1) := by
          have hcont : ContinuousAt (fun q : ℝ => (r : ℝ) / ∑ j ∈ range r, q ^ j) 1 := by
            refine continuousAt_const.div
              (tendsto_finsetSum (range r) fun j _ => (continuous_pow j).continuousAt) ?_
            simp [hr.ne']
          have hval : (r : ℝ) / ∑ j ∈ range r, (1 : ℝ) ^ j = 1 := by
            simp [hr.ne']
          simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hcont.tendsto
        rw [bernoulli_zero, Rat.cast_one]
        exact tendsto_nhds_unique (hL 0) (hlim0.congr' h0.symm)
      | succ m =>
        have hrec : (fun q : ℝ => q ^ r * ∑ j ∈ range (m + 2),
                ((m + 2).choose j : ℝ) * q ^ j * extendedCarlitzBetaPoly q r j 0) =ᶠ[𝓝[<] 1]
            fun q : ℝ => (1 - q ^ (r + (m + 2))) * extendedCarlitzBetaPoly q r (m + 2) 0 := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
          have h := (extendedCarlitzBetaPoly_closed_forms q hq.1 (ne_of_lt hq.2) r).2.2
            (m + 2) (by omega)
          rw [sum_range_succ _ (m + 2), Nat.choose_self, Nat.cast_one, one_mul] at h
          rw [pow_add]
          linear_combination h
        have hlimL : Tendsto (fun q : ℝ => q ^ r * ∑ j ∈ range (m + 2),
            ((m + 2).choose j : ℝ) * q ^ j * extendedCarlitzBetaPoly q r j 0) (𝓝[<] 1)
            (𝓝 (∑ j ∈ range (m + 2), ((m + 2).choose j : ℝ) * L j)) := by
          have hq : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          have hsum := tendsto_finsetSum (range (m + 2)) fun j _ =>
            ((tendsto_const_nhds (x := ((m + 2).choose j : ℝ))).mul (hq.pow j)).mul (hL j)
          simpa using (hq.pow r).mul hsum
        have hlimR : Tendsto (fun q : ℝ =>
            (1 - q ^ (r + (m + 2))) * extendedCarlitzBetaPoly q r (m + 2) 0)
            (𝓝[<] 1) (𝓝 0) := by
          have hq : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq.pow (r + (m + 2)))).mul
            (hL (m + 2))
        have hsumL : ∑ j ∈ range (m + 2), ((m + 2).choose j : ℝ) * L j = 0 :=
          tendsto_nhds_unique hlimL (hlimR.congr' hrec.symm)
        have hsumB :
            ∑ j ∈ range (m + 2), ((m + 2).choose j : ℝ) * (bernoulli j : ℝ) = 0 := by
          have hq := sum_bernoulli (m + 2)
          have hne : (m + 2 : ℕ) ≠ 1 := by omega
          simp only [hne, ↓reduceIte] at hq
          exact_mod_cast hq
        rw [sum_range_succ _ (m + 1)] at hsumL hsumB
        have hprev : ∑ j ∈ range (m + 1), ((m + 2).choose j : ℝ) * L j =
            ∑ j ∈ range (m + 1), ((m + 2).choose j : ℝ) * (bernoulli j : ℝ) :=
          sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
        have hcoeff : ((m + 2).choose (m + 1) : ℝ) ≠ 0 := by
          rw [Nat.choose_succ_self_right]
          exact Nat.cast_ne_zero.mpr (by omega)
        have hdiff : ((m + 2).choose (m + 1) : ℝ) * L (m + 1) =
            ((m + 2).choose (m + 1) : ℝ) * (bernoulli (m + 1) : ℝ) := by linarith
        exact mul_left_cancel₀ hcoeff hdiff
  -- Now identify the `tsum` with `extendedCarlitzBetaPoly q r n 0` on `(0, 1)`.
  have htsum : (fun q : ℝ => ∑' k : ℕ,
      ((r : ℝ) * q ^ (r * k) - ((n : ℝ) + r) * q ^ ((r + 1) * k)) * qBracket q k ^ (n - 1))
      =ᶠ[𝓝[<] 1] fun q : ℝ => extendedCarlitzBetaPoly q r n 0 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hq0 : 0 < q := hq.1
    have hq1 : q < 1 := hq.2
    have hq1' : q ≠ 1 := ne_of_lt hq1
    have hbeta := extendedCarlitzBeta_eq_tsum q hq0 hq1 r n hn
    rw [ite_eq_right hr.ne'] at hbeta
    rw [hbeta]
    have hs1 : Summable fun k : ℕ => q ^ ((r + 1) * k) * qBracket q (k : ℝ) ^ (n - 1) :=
      summable_qpow_mul_qBracket_pow hq0 hq1 (r + 1) (n - 1) (by omega)
    have hs2 : Summable fun k : ℕ => q ^ (r * k) * qBracket q (k : ℝ) ^ n :=
      summable_qpow_mul_qBracket_pow hq0 hq1 r n hr
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left (-n : ℝ)).tsum_add
      (hs2.mul_left ((r : ℝ) * (1 - q)))]
    congr 1
    funext k
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hqB : (1 - q) * qBracket q (k : ℝ) = 1 - q ^ k := by
      have h := sub_one_mul_qBracket_natCast hq1' k
      linarith
    rw [Nat.add_sub_cancel, pow_succ, Nat.add_mul, one_mul, pow_add]
    linear_combination -((r : ℝ) * q ^ (r * k) * qBracket q (k : ℝ) ^ m) * hqB
  have hlim := hL n
  rw [hL_eq n] at hlim
  exact hlim.congr' htsum.symm

end

end MetaMathlibExt
