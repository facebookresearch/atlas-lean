/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.StirlingSecondExplicit

/-!
# Alternating Stirling sums with `binom{n+1}{k+2}`

The Alzer–Richards sums of normalized Stirling numbers of the second kind with
`binom{n+1}{k+2}` weights give `r * B_{r-1} + (n + r) * B_r` for `1 ≤ r ≤ n`,
with an explicit correction in degree `n + 1`.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial
Identities and Various Related Results*, INTEGERS 25 (2025), Article A61.
-/

namespace MetaMathlibExt

open Finset PowerSeries

namespace sum_choose_add_two_div_choose_mul_stirlingSecond

private noncomputable def expTail : PowerSeries ℚ :=
  mk fun i => coeff (i + 1) (exp ℚ)

private theorem expTail_mul_X : expTail * X = exp ℚ - 1 := by
  simpa [expTail] using (sub_const_eq_shift_mul_X (exp ℚ)).symm

private theorem factorial_mul_coeff_expTail_pow (r k : ℕ) :
    (r.factorial : ℚ) * coeff r (expTail ^ k) =
      (Nat.stirlingSecond (r + k) k : ℚ) / ((r + k).choose k : ℚ) := by
  have h : (Nat.stirlingSecond (r + k) k : ℚ) * k.factorial =
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k - j) * k.choose j * (j : ℚ) ^ (r + k) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact stirlingSecond_mul_factorial_eq_sum (r + k) k
  have hc : coeff (r + k) ((exp ℚ - 1) ^ k) =
      (Nat.stirlingSecond (r + k) k : ℚ) * k.factorial / (r + k).factorial := by
    rw [show exp ℚ - 1 = exp ℚ + C (-1 : ℚ) by simp [sub_eq_add_neg],
      add_pow, map_sum, h, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_mul_natCast, ← map_pow, coeff_mul_C, exp_pow_eq_rescale_exp, coeff_rescale,
      coeff_exp]
    simp
    ring
  rw [← expTail_mul_X, mul_pow, coeff_mul_X_pow] at hc
  rw [hc, Nat.cast_choose ℚ (Nat.le_add_left k r), Nat.add_sub_cancel]
  field_simp

private theorem bernoulli_sq :
    (bernoulliPowerSeries ℚ) ^ 2 =
      bernoulliPowerSeries ℚ - X * bernoulliPowerSeries ℚ -
        X * derivative (bernoulliPowerSeries ℚ) := by
  have hB := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hE : derivative (exp ℚ - 1 : ℚ⟦X⟧) = exp ℚ := by
    rw [map_sub, derivative_exp, derivative_one, sub_zero]
  have hderiv : derivative (bernoulliPowerSeries ℚ * (exp ℚ - 1)) = 1 := by
    rw [hB, derivative_X]
  rw [derivative.leibniz] at hderiv
  simp only [smul_eq_mul] at hderiv
  rw [hE] at hderiv
  linear_combination bernoulliPowerSeries ℚ * hderiv -
    (bernoulliPowerSeries ℚ + derivative (bernoulliPowerSeries ℚ)) * hB

/-- The `r`-th coefficient of `bernoulliPowerSeries ℚ`, multiplied by `r!`, is `B_r`. -/
private theorem factorial_mul_coeff_bernoulliPowerSeries (r : ℕ) :
    (r.factorial : ℚ) * coeff r (bernoulliPowerSeries ℚ) = bernoulli r := by
  simp [bernoulliPowerSeries]
  field_simp

private theorem factorial_mul_coeff_bernoulli_sq (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℚ) * coeff r ((bernoulliPowerSeries ℚ) ^ 2) =
      (1 - r) * bernoulli r - r * bernoulli (r - 1) := by
  cases r with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    rw [bernoulli_sq, map_sub, map_sub, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_derivative]
    have h1 := factorial_mul_coeff_bernoulliPowerSeries (s + 1)
    have h0 := factorial_mul_coeff_bernoulliPowerSeries s
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h1 ⊢
    linear_combination -(s : ℚ) * h1 - ((s : ℚ) + 1) * h0

private theorem binomial_series_two (n : ℕ) :
    ∑ k ∈ range n, (-expTail) ^ k * ((n + 1).choose (k + 2) : ℕ) =
      (bernoulliPowerSeries ℚ) ^ 2 * (1 - expTail) ^ (n + 1) -
        (bernoulliPowerSeries ℚ) ^ 2 +
        ((n + 1 : ℕ) : PowerSeries ℚ) * bernoulliPowerSeries ℚ := by
  have hB : bernoulliPowerSeries ℚ * expTail = 1 := by
    apply mul_right_cancel₀ (X_ne_zero (R := ℚ))
    rw [one_mul, mul_assoc, expTail_mul_X, bernoulliPowerSeries_mul_exp_sub_one]
  have hexp : (1 : PowerSeries ℚ) - expTail = -expTail + 1 := by ring
  have hbin : (1 - expTail) ^ (n + 1) =
      (∑ k ∈ range n, (-expTail) ^ k * ((n + 1).choose (k + 2) : ℕ)) *
        expTail ^ 2 - ((n + 1 : ℕ) : PowerSeries ℚ) * expTail + 1 := by
    rw [hexp, add_pow]
    simp only [one_pow, mul_one]
    rw [sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h2 : (∑ k ∈ range (n + 1),
          (-expTail) ^ (k + 1) * ((n + 1).choose (k + 1) : ℕ)) =
        (-expTail) * ((n + 1 : ℕ) : PowerSeries ℚ) +
          (∑ k ∈ range n,
            (-expTail) ^ (k + 2) * ((n + 1).choose (k + 2) : ℕ)) := by
      rw [sum_range_succ']
      simp only [pow_one, Nat.choose_one_right, zero_add]
      have hS : (∑ k ∈ range n,
            (-expTail) ^ (k + 1 + 1) * ((n + 1).choose (k + 1 + 1) : ℕ)) =
          ∑ k ∈ range n,
            (-expTail) ^ (k + 2) * ((n + 1).choose (k + 2) : ℕ) := by
        refine sum_congr rfl fun k _ => ?_
        have hk1 : k + 1 + 1 = k + 2 := by omega
        rw [hk1]
      rw [hS]
      ac_rfl
    rw [h2]
    have hS2 : (∑ k ∈ range n,
          (-expTail) ^ (k + 2) * ((n + 1).choose (k + 2) : ℕ)) =
        (∑ k ∈ range n, (-expTail) ^ k * ((n + 1).choose (k + 2) : ℕ)) *
          expTail ^ 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add]
      have hneg : (-expTail : PowerSeries ℚ) ^ 2 = expTail ^ 2 := by ring
      rw [hneg]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [hS2]
    ring
  rw [hbin]
  linear_combination
    (((n + 1 : ℕ) : PowerSeries ℚ) * bernoulliPowerSeries ℚ -
      (∑ k ∈ range n, (-expTail) ^ k * ((n + 1).choose (k + 2) : ℕ)) *
        (1 + bernoulliPowerSeries ℚ * expTail)) * hB

private theorem sum_eq_coeff (n r : ℕ) :
    ∑ k ∈ range n, (-1 : ℚ) ^ k *
        (((n + 1).choose (k + 2) : ℚ) / ((r + k).choose k : ℚ)) *
          (Nat.stirlingSecond (r + k) k : ℚ) =
      (r.factorial : ℚ) * coeff r
        ((bernoulliPowerSeries ℚ) ^ 2 * (1 - expTail) ^ (n + 1) -
          (bernoulliPowerSeries ℚ) ^ 2 +
          ((n + 1 : ℕ) : PowerSeries ℚ) * bernoulliPowerSeries ℚ) := by
  rw [← binomial_series_two, map_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hsign : (-expTail) ^ k = C ((-1 : ℚ) ^ k) * expTail ^ k := by
    rw [map_pow, map_neg, map_one, neg_eq_neg_one_mul expTail, mul_pow]
  rw [hsign, coeff_mul_natCast, coeff_C_mul]
  linear_combination
    -((-1 : ℚ) ^ k * (n + 1).choose (k + 2)) * factorial_mul_coeff_expTail_pow r k

end sum_choose_add_two_div_choose_mul_stirlingSecond

open sum_choose_add_two_div_choose_mul_stirlingSecond in
/-- **Alternating Stirling sums with $\binom{n+1}{k+2}$.** Write $S(n, k)$ for the Stirling
numbers of the second kind and $B_n$ for the Bernoulli numbers, with $B_1 = -1/2$. Let
$n \ge 1$ be a natural number. Then for every natural number $r$ with $1 \le r \le n$,
$$
\sum_{k=0}^{n-1} (-1)^k \frac{\binom{n+1}{k+2}}{\binom{r+k}{k}} S(r+k, k) =
r B_{r-1} + (n + r) B_r,
$$
and
$$
\sum_{k=0}^{n-1} (-1)^k \frac{\binom{n+1}{k+2}}{\binom{n+1+k}{k}} S(n+1+k, k) =
(-1/2)^{n+1} (n+1)! + (n+1) B_n + (2n+1) B_{n+1}.
$$

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Theorem 4, Equation (6). -/
public theorem sum_choose_add_two_div_choose_mul_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    (∀ r, 1 ≤ r → r ≤ n → ∑ k ∈ range n, (-1 : ℚ) ^ k *
        (((n + 1).choose (k + 2) : ℚ) / ((r + k).choose k : ℚ)) *
          (Nat.stirlingSecond (r + k) k : ℚ) = r * bernoulli (r - 1) + (n + r) * bernoulli r) ∧
      ∑ k ∈ range n, (-1 : ℚ) ^ k *
          (((n + 1).choose (k + 2) : ℚ) / ((n + 1 + k).choose k : ℚ)) *
            (Nat.stirlingSecond (n + 1 + k) k : ℚ) =
        (-1 / 2 : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ) + (n + 1) * bernoulli n +
          (2 * n + 1) * bernoulli (n + 1) := by
  let g : PowerSeries ℚ := mk fun i => coeff (i + 1) (1 - expTail)
  have hshift : 1 - expTail = g * X := by
    have hzero : constantCoeff (1 - expTail) = 0 := by
      rw [map_sub, map_one]
      norm_num [expTail, coeff_exp]
    calc
      1 - expTail = g * X + C (constantCoeff (1 - expTail)) := eq_shift_mul_X_add_const _
      _ = g * X := by rw [hzero, map_zero, add_zero]
  have hg : constantCoeff g = -1 / 2 := by norm_num [g, expTail, coeff_exp, Nat.factorial]
  have hfactor : (bernoulliPowerSeries ℚ) ^ 2 * (1 - expTail) ^ (n + 1) =
      ((bernoulliPowerSeries ℚ) ^ 2 * g ^ (n + 1)) * X ^ (n + 1) := by
    rw [hshift, mul_pow, mul_assoc]
  have hB0 : constantCoeff (bernoulliPowerSeries ℚ) = 1 := by
    simp [bernoulliPowerSeries]
  constructor
  · intro r hr1 hr2
    rw [sum_eq_coeff, hfactor, map_add, map_sub, coeff_mul_X_pow',
      ite_eq_right (by omega), coeff_natCast_mul]
    have h1 := factorial_mul_coeff_bernoulliPowerSeries r
    have h2 := factorial_mul_coeff_bernoulli_sq r hr1
    push_cast
    linear_combination -h2 + ((n : ℚ) + 1) * h1
  · rw [sum_eq_coeff, hfactor, map_add, map_sub, coeff_mul_X_pow', ite_eq_left le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, hg, hB0,
      coeff_natCast_mul]
    have h1 := factorial_mul_coeff_bernoulliPowerSeries (n + 1)
    have h2 := factorial_mul_coeff_bernoulli_sq (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    push_cast at h1 h2 ⊢
    linear_combination -h2 + ((n : ℚ) + 1) * h1

end MetaMathlibExt
