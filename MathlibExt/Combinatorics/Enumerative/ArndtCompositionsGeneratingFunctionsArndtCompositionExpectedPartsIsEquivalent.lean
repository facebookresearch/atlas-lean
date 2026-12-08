/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.ReducedAntiPalindromicGeneratingFunction

/-!
# Expected number of parts of an Arndt composition

The length derivative of the bivariate generating function gives a recurrence for the first
moment. An explicit expression in consecutive Fibonacci numbers then yields the asymptotic
expected number of parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35 (arXiv:2311.15388), Theorem 5.
-/

namespace MetaMathlibExt

private noncomputable def partsPolynomial (n : ℕ) : Polynomial ℝ :=
  (PowerSeries.coeff n (bivariateCountGF (arndtCompositionCount (fun _ => True)))).map
    (Int.castRingHom ℝ)

private noncomputable def moment (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ)

private lemma partsPolynomial_eq (n : ℕ) :
    partsPolynomial n = ∑ m ∈ Finset.range (n + 1),
      (arndtCompositionCount (fun _ => True) n m : Polynomial ℝ) * Polynomial.X ^ m := by
  simp [partsPolynomial, coeff_bivariateCountGF, Polynomial.map_sum]

private lemma partsPolynomial_eval (n : ℕ) (hn : 1 ≤ n) :
    (partsPolynomial n).eval 1 = (Nat.fib n : ℝ) := by
  rw [partsPolynomial_eq]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  exact_mod_cast arndtComposition_total_eq_fib.2 n hn

private lemma partsPolynomial_derivative (n : ℕ) :
    (partsPolynomial n).derivative.eval 1 = moment n := by
  rw [partsPolynomial_eq]
  simp [Polynomial.eval_finsetSum, Polynomial.derivative_X_pow, moment, mul_comm]

private lemma partsPolynomial_recurrence (n : ℕ) :
    partsPolynomial (n + 4) - partsPolynomial (n + 3) - partsPolynomial (n + 2) +
        partsPolynomial (n + 1) - partsPolynomial (n + 1) * Polynomial.X ^ 2 = 0 := by
  have h := bivariateCountGF_reducedAntiPalindromic
  have hc : reducedAntiPalindromicCompositionCount =
      arndtCompositionCount (fun _ => True) :=
    funext fun n => funext fun m =>
      reducedAntiPalindromicCompositionCount_eq_arndtCompositionCount n m
  rw [hc] at h
  have hcoeff := congrArg (PowerSeries.coeff (n + 4)) h
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, ← mul_assoc] at hcoeff
  simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
    le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.reduceSubDiff,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
    OfNat.ofNat_ne_zero, and_false, PowerSeries.coeff_X, Nat.reduceEqDiff,
    sub_self, PowerSeries.coeff_X_pow, add_zero, PowerSeries.coeff_succ_C] at hcoeff
  have hr := congrArg (Polynomial.map (Int.castRingHom ℝ)) hcoeff
  simpa [partsPolynomial, Polynomial.map_sub, Polynomial.map_add] using hr

private lemma moment_recurrence (n : ℕ) :
    moment (n + 4) = moment (n + 3) + moment (n + 2) + 2 * (Nat.fib (n + 1) : ℝ) := by
  have h := congrArg (fun p : Polynomial ℝ => p.derivative.eval 1)
    (partsPolynomial_recurrence n)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat,
    Polynomial.eval_C, Polynomial.derivative_zero, Polynomial.eval_zero,
    one_pow, mul_one, partsPolynomial_derivative,
    partsPolynomial_eval (n + 1) (by omega)] at h
  linarith

private lemma moment_formula (n : ℕ) :
    5 * moment (n + 2) = (27 - 8 * (n + 2 : ℝ)) * (Nat.fib (n + 2) : ℝ) +
      (6 * (n + 2 : ℝ) - 15) * (Nat.fib (n + 3) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : moment 2 = 1 := by
      have hcount : (∑ m ∈ Finset.range 3,
          m * arndtCompositionCount (fun _ => True) 2 m : ℕ) = 1 := by decide
      unfold moment
      exact_mod_cast hcount
    norm_num [h]
  | one =>
    have h : moment 3 = 3 := by
      have hcount : (∑ m ∈ Finset.range 4,
          m * arndtCompositionCount (fun _ => True) 3 m : ℕ) = 3 := by decide
      unfold moment
      exact_mod_cast hcount
    norm_num [h]
  | more n ih ih₁ =>
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih₁ ⊢
    rw [moment_recurrence]
    have hf₂ : (Nat.fib (n + 3) : ℝ) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
      norm_cast
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        (Nat.fib_add_two (n := n + 1)).trans (Nat.add_comm _ _)
    have hf₃ : (Nat.fib (n + 4) : ℝ) = Nat.fib (n + 3) + Nat.fib (n + 2) := by
      norm_cast
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        (Nat.fib_add_two (n := n + 2)).trans (Nat.add_comm _ _)
    have hf₄ : (Nat.fib (n + 5) : ℝ) = Nat.fib (n + 4) + Nat.fib (n + 3) := by
      norm_cast
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        (Nat.fib_add_two (n := n + 3)).trans (Nat.add_comm _ _)
    push_cast at ih ih₁ ⊢
    nlinarith

private lemma moment_normalized_tendsto :
    Filter.Tendsto (fun n : ℕ => moment n / (Nat.fib n : ℝ) / n)
      Filter.atTop (nhds (3 / Real.sqrt 5 - 1)) := by
  have hi : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hi.const_mul 27).sub_const 8).div_const 5).add
    (((Filter.Tendsto.const_sub 6 (hi.const_mul 15)).div_const 5).mul
      tendsto_fib_succ_div_fib_atTop)
  have hconstant : (27 * (0 : ℝ) - 8) / 5 + (6 - 15 * 0) / 5 * Real.goldenRatio =
      3 / Real.sqrt 5 - 1 := by
    have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    rw [Real.goldenRatio]
    field_simp [hs]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [hconstant] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf0 : (Nat.fib n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.fib_pos.mpr (show 0 < n by omega)))
  have hformula := moment_formula (n - 2)
  have hn₂ : n - 2 + 2 = n := by omega
  have hn₃ : n - 2 + 3 = n + 1 := by omega
  simp only [hn₂, hn₃, Nat.cast_sub hn, Nat.cast_ofNat, sub_add_cancel] at hformula
  field_simp [hn0, hf0]
  nlinarith

@[expose] public section

/-- **Expected number of parts of an Arndt composition.** Let $a(n, m)$ be the number of Arndt
compositions of $n$ with $m$ parts, and $F_n$ the $n$-th Fibonacci number ($F_0 = 0$, $F_1 = 1$).
Then
$$\frac{1}{F_n} \sum_{m=0}^{n} m\, a(n, m) \sim \left(\frac{3}{\sqrt 5} - 1\right) n
\quad (n \to \infty).$$

Since there are $F_n$ Arndt compositions of $n$ for $n \ge 1$, the left side is the expected
number of parts of a uniformly random Arndt composition of $n$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 5 (`integers-2024-A35-thm-5`). -/
public theorem arndtComposition_expected_parts_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ =>
        (∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ)) /
          (Nat.fib n : ℝ))
      (fun n : ℕ => (3 / Real.sqrt 5 - 1) * n) := by
  have hc : (3 / Real.sqrt 5 - 1 : ℝ) ≠ 0 := by
    have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    have hs₃ : Real.sqrt 5 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    apply ne_of_gt
    exact sub_pos.mpr ((lt_div_iff₀ hs).mpr (by linarith))
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Filter.Tendsto (fun n : ℕ => moment n / (Nat.fib n : ℝ) /
    ((3 / Real.sqrt 5 - 1) * n)) Filter.atTop (nhds 1)
  have h := moment_normalized_tendsto.div_const (3 / Real.sqrt 5 - 1)
  rw [div_self hc] at h
  simpa only [Pi.div_apply, moment, div_div, mul_assoc, mul_left_comm, mul_comm] using h

end

end MetaMathlibExt
