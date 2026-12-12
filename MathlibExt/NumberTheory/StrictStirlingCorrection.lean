/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Strict exponential corrections to Stirling's main term -/

public section

namespace MetaMathlibExt

open Real

private theorem first_term_le_step (m : ℕ) :
    1 / (3 * (2 * (m + 1) + 1) ^ 2 : ℝ) ≤
      stirlingRemainder (m + 1) - stirlingRemainder (m + 2) := by
  have h := le_hasSum (Stirling.log_stirlingSeq_sdiff_hasSum m) 0 (fun j _ => by positivity)
  simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.cast_add] at h
  have bridge (n : ℕ) (hn : 0 < n) : log (Stirling.stirlingSeq n) =
      stirlingRemainder n + log π / 2 := by
    rw [Stirling.log_stirlingSeq_formula, log_factorial_stirlingRemainder n hn]
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp (disch := positivity) only [log_div, log_mul, log_exp]
    ring
  rw [bridge _ (by omega), bridge _ (by omega), add_sub_add_right_eq_sub] at h
  convert h using 1
  field_simp
  ring

/-- **Strict enclosure of the logarithmic factorial correction.**
For every positive integer $n$, the natural logarithm of the ratio of $n!$ to
$\sqrt{2\pi n}(n/e)^n$ is strictly between $1/(12n+1)$ and $1/(12n)$.
Neither endpoint can be attained at any positive index.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, §A.3.5, Lemma A.21, p. 456. The displayed factorial bounds
use the exponential of each endpoint. Here the equivalent natural-log form is given with the
necessary hypothesis $n>0$ explicit. -/
theorem stirlingRemainder_strict_bounds (n : ℕ) (hn : 0 < n) :
    1 / (12 * n + 1 : ℝ) < stirlingRemainder n ∧ stirlingRemainder n < 1 / (12 * n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have lower := (stirlingRemainder_bounds (m + 2) (by omega)).1
  have upper := (stirlingRemainder_bounds (m + 2) (by omega)).2
  have step := stirlingRemainder_sub_lt (a := m + 1) (b := m + 2) (by omega) (by omega)
  have first := first_term_le_step m
  push_cast at lower upper step ⊢
  have gap : 1 / (12 * (m + 1) + 1 : ℝ) - 1 / (12 * (m + 2) + 1) <
      1 / (3 * (2 * (m + 1) + 1) ^ 2) := by
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  constructor <;> linarith

/-- **Factorial lies strictly between the two exponential Stirling estimates.**
For a positive natural number $n$, multiply $\sqrt{2\pi n}(n/e)^n$ first by $e^{1/(12n+1)}$
and then by $e^{1/(12n)}$. The first product is smaller than $n!$, and the second is larger.
Here $e$ is the base of the natural logarithm; there are no unspecified asymptotic constants.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, Lemma A.21, p. 456. The two strict estimates are as displayed;
the quantifier here explicitly excludes zero, where the upper exponent in the draft is undefined. -/
theorem factorial_strict_stirling_bounds (n : ℕ) (hn : 0 < n) :
    let main : ℝ := √(2 * π * n) * (n / exp 1) ^ n
    main * exp (1 / (12 * n + 1)) < n.factorial ∧
      (n.factorial : ℝ) < main * exp (1 / (12 * n)) := by
  dsimp only
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < √(2 * π * n) * (n / exp 1) ^ n := by positivity
  rw [← log_lt_log_iff (mul_pos hp (exp_pos _)) (by positivity),
    ← log_lt_log_iff (by positivity) (mul_pos hp (exp_pos _))]
  obtain ⟨hl, hu⟩ := stirlingRemainder_strict_bounds n hn
  simp (disch := positivity) only [log_mul, Real.log_exp, log_sqrt, Real.log_pow,
    log_div, log_factorial_stirlingRemainder n hn] at *
  constructor <;> linarith

/-- **An explicit error radius for the midpoint correction.**
Let $n$ be a positive integer. Approximate the natural logarithm of the ratio of $n!$ to
$\sqrt{2\pi n}(n/e)^n$ by the midpoint of $1/(12n+1)$ and $1/(12n)$. The absolute error is
strictly smaller than $1/(24n(12n+1))$ at every positive $n$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, Lemma A.21, p. 456, gives strict upper and lower factorial
estimates. The centered logarithmic estimate and its finite error radius are derived here. -/
theorem stirlingRemainder_midpoint_error (n : ℕ) (hn : 0 < n) :
    |stirlingRemainder n - (1 / (12 * n + 1) + 1 / (12 * n)) / 2| <
      1 / (24 * n * (12 * n + 1)) := by
  obtain ⟨hl, hu⟩ := stirlingRemainder_strict_bounds n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : (1 / (12 * n : ℝ) - 1 / (12 * n + 1)) / 2 =
      1 / (24 * n * (12 * n + 1)) := by field_simp; ring
  rw [← hr, abs_lt]
  constructor <;> linarith

end MetaMathlibExt
