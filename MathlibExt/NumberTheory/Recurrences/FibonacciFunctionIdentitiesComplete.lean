/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.SpecialFunctions.Pow.NegRpowBranch
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.GeneralizedFibonacciIdentities

/-!
# Remaining Fibonacci identities via Fibonacci functions

Proves the remaining four statements from Kunle Adegoke, *Fibonacci Identities via Fibonacci
Functions*, Journal of Integer Sequences 27 (2024), Article 24.6.2 (arXiv `2311.06287v4`):

* `fib_cube_mul_sum_choose_lucas_pow` (Proposition 5): weighted binomial sum with even powers of
  a Lucas number, proved via the second-order Chebyshev-type recurrences for
  `∑ j ≤ n, choose (n + j) (2 * j) * t ^ j` and `∑ j ≤ n, j * choose (n + j) (2 * j) * t ^ j`.
* `alternating_sum_fib_sq_fib_div_fib_pow_four_sub` (Proposition 10): alternating finite
  Fibonacci and Lucas sums from the Gelin–Cesàro identity, proved by induction and telescoping.
* `gibonacci_seed_lucas_like_identity` (Proposition 29): seed form of a Lucas-type product
  identity for two integer-indexed gibonacci sequences.
* `generalizedFibonacci_function_deriv_re` (Theorem 15): real part of the derivative of the
  generalized Fibonacci function at every integer `j`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

private noncomputable def phi : ℝ := (1 + √5) / 2
private noncomputable def psi : ℝ := (1 - √5) / 2

private theorem phi_add_psi : phi + psi = 1 := by
  unfold phi psi; ring

private theorem phi_mul_psi : phi * psi = -1 := by
  unfold phi psi
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination -h5 / 4

private theorem phi_sub_psi : phi - psi = √5 := by
  unfold phi psi; ring

private theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 4

private theorem psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 4

private theorem sqrt5_mul_fib_eq (m : ℕ) :
    √5 * (Nat.fib m : ℝ) = phi ^ m - psi ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [phi_sub_psi]
  | more k ih₀ ih₁ =>
    rw [Nat.fib_add_two]
    push_cast
    linear_combination ih₁ + ih₀ - phi ^ k * phi_sq + psi ^ k * psi_sq

private theorem lucasNumber_eq_pow_add (m : ℕ) :
    (lucasNumber m : ℝ) = phi ^ m + psi ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasNumber_zero]; ring
  | one => simp [lucasNumber_one, phi_add_psi]
  | more k ih₀ ih₁ =>
    rw [lucasNumber_add_two]
    push_cast
    linear_combination ih₁ + ih₀ - phi ^ k * phi_sq - psi ^ k * psi_sq

private theorem choose_second_diff (m r : ℕ) :
    ((m + 2).choose (r + 2) : ℝ) - 2 * ((m + 1).choose (r + 2) : ℝ) +
        (m.choose (r + 2) : ℝ) = (m.choose r : ℝ) := by
  have h1 : (m + 2).choose (r + 2) = (m + 1).choose (r + 2) + (m + 1).choose (r + 1) := by
    rw [Nat.choose_succ_succ (m + 1) (r + 1), add_comm]
  have h2 : (m + 1).choose (r + 2) = m.choose (r + 2) + m.choose (r + 1) := by
    rw [Nat.choose_succ_succ m (r + 1), add_comm]
  have h3 : (m + 1).choose (r + 1) = m.choose (r + 1) + m.choose r := by
    rw [Nat.choose_succ_succ m r, add_comm]
  have h1' : ((m + 2).choose (r + 2) : ℝ) =
      ((m + 1).choose (r + 2) : ℝ) + ((m + 1).choose (r + 1) : ℝ) := by exact_mod_cast h1
  have h2' : ((m + 1).choose (r + 2) : ℝ) =
      (m.choose (r + 2) : ℝ) + (m.choose (r + 1) : ℝ) := by exact_mod_cast h2
  have h3' : ((m + 1).choose (r + 1) : ℝ) =
      (m.choose (r + 1) : ℝ) + (m.choose r : ℝ) := by exact_mod_cast h3
  linarith

private theorem chebyshev_sum_rec (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (n + 3), ((n + 2 + j).choose (2 * j) : ℝ) * t ^ j =
      (2 + t) * (∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) -
        ∑ j ∈ Finset.range (n + 1), ((n + j).choose (2 * j) : ℝ) * t ^ j := by
  have h_pad :
      ∑ j ∈ Finset.range (n + 3), ((n + 2 + j).choose (2 * j) : ℝ) * t ^ j -
        2 * (∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) +
        ∑ j ∈ Finset.range (n + 1), ((n + j).choose (2 * j) : ℝ) * t ^ j =
      t * ∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j := by
    have hA :
        ∑ j ∈ Finset.range (n + 3), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j =
          ∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hA2 :
        2 * (∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) =
          2 * (∑ j ∈ Finset.range (n + 3), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) :=
      congrArg (2 * ·) hA.symm
    have hB :
        ∑ j ∈ Finset.range (n + 3), ((n + j).choose (2 * j) : ℝ) * t ^ j =
          ∑ j ∈ Finset.range (n + 1), ((n + j).choose (2 * j) : ℝ) * t ^ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hA2, ← hB, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    rw [show (1 : ℝ) - 2 + 1 = 0 by ring, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiff := choose_second_diff (n + j + 1) (2 * j)
    have e1 : n + j + 1 + 2 = n + 2 + (j + 1) := by omega
    have e2 : n + j + 1 + 1 = n + 1 + (j + 1) := by omega
    have e3 : n + j + 1 = n + (j + 1) := by omega
    have e4 : 2 * j + 2 = 2 * (j + 1) := by omega
    have e5 : n + j + 1 = n + 1 + j := by omega
    rw [e1, e2, e4] at hdiff
    rw [show t ^ (j + 1) = t * t ^ j by ring, ← e3, ← e5]
    linear_combination hdiff * (t * t ^ j)
  linarith

private theorem chebyshev_weighted_sum_rec (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (n + 3), (j : ℝ) * ((n + 2 + j).choose (2 * j) : ℝ) * t ^ j =
      (2 + t) * (∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) -
        (∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((n + j).choose (2 * j) : ℝ) * t ^ j) +
        t * (∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) := by
  have h_pad :
      ∑ j ∈ Finset.range (n + 3), (j : ℝ) * ((n + 2 + j).choose (2 * j) : ℝ) * t ^ j -
        2 * (∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) +
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((n + j).choose (2 * j) : ℝ) * t ^ j =
      t * (∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) +
        t * (∑ j ∈ Finset.range (n + 2), ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) := by
    have hA :
        ∑ j ∈ Finset.range (n + 3), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j =
          ∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hA2 :
        2 * (∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) =
          2 * (∑ j ∈ Finset.range (n + 3), (j : ℝ) * ((n + 1 + j).choose (2 * j) : ℝ) * t ^ j) :=
      congrArg (2 * ·) hA.symm
    have hB :
        ∑ j ∈ Finset.range (n + 3), (j : ℝ) * ((n + j).choose (2 * j) : ℝ) * t ^ j =
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((n + j).choose (2 * j) : ℝ) * t ^ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hA2, ← hB, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_self, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiff := choose_second_diff (n + j + 1) (2 * j)
    have e1 : n + j + 1 + 2 = n + 2 + (j + 1) := by omega
    have e2 : n + j + 1 + 1 = n + 1 + (j + 1) := by omega
    have e3 : n + j + 1 = n + (j + 1) := by omega
    have e4 : 2 * j + 2 = 2 * (j + 1) := by omega
    have e5 : n + j + 1 = n + 1 + j := by omega
    rw [e1, e2, e4] at hdiff
    rw [show t ^ (j + 1) = t * t ^ j by ring, ← e3, ← e5]
    push_cast
    linear_combination hdiff * (((j : ℝ) + 1) * (t * t ^ j))
  linarith

private theorem fib_mul_chebyshev_sum_eq (k n : ℕ) :
    (Nat.fib k : ℝ) * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((k + 1) * (n + j)) * ((n + j).choose (2 * j) : ℝ) *
          (lucasNumber k : ℝ) ^ (2 * j) =
      (Nat.fib ((2 * n + 1) * k) : ℝ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  let s : ℝ := (-1 : ℝ) ^ (k + 1)
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hLk2 : (lucasNumber (2 * k) : ℝ) = (lucasNumber k : ℝ) ^ 2 + 2 * s := by
    rw [lucasNumber_eq_pow_add (2 * k), lucasNumber_eq_pow_add k]
    have h1 : phi ^ (2 * k) = (phi ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    have h2 : psi ^ (2 * k) = (psi ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    have hprod : (phi * psi) ^ k = (-1 : ℝ) ^ k := by rw [phi_mul_psi]
    have hs' : s = -((-1 : ℝ) ^ k) := by dsimp [s]; rw [pow_succ]; ring
    rw [h1, h2, hs', ← hprod, mul_pow]
    ring
  have hprod2k : phi ^ (2 * k) * psi ^ (2 * k) = 1 := by
    rw [← mul_pow, phi_mul_psi, pow_mul]; norm_num
  have hFrec : ∀ m : ℕ, (Nat.fib ((2 * (m + 2) + 1) * k) : ℝ) =
      (lucasNumber (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) -
        (Nat.fib ((2 * m + 1) * k) : ℝ) := by
    intro m
    apply mul_left_cancel₀ h5ne
    have h1 := sqrt5_mul_fib_eq ((2 * (m + 2) + 1) * k)
    have h2 := sqrt5_mul_fib_eq ((2 * (m + 1) + 1) * k)
    have h3 := sqrt5_mul_fib_eq ((2 * m + 1) * k)
    have hL := lucasNumber_eq_pow_add (2 * k)
    have hp1 : (2 * (m + 2) + 1) * k = (2 * (m + 1) + 1) * k + 2 * k := by ring
    have hp2 : (2 * (m + 1) + 1) * k = (2 * m + 1) * k + 2 * k := by ring
    rw [mul_sub, h1, show √5 * ((lucasNumber (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ)) =
      (lucasNumber (2 * k) : ℝ) * (√5 * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ)) by ring, h2, h3,
      hL, hp1, pow_add, pow_add, hp2, pow_add, pow_add]
    linear_combination -(phi ^ ((2 * m + 1) * k) - psi ^ ((2 * m + 1) * k)) * hprod2k
  have hrew : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ ((k + 1) * (m + j)) * ((m + j).choose (2 * j) : ℝ) *
            (lucasNumber k : ℝ) ^ (2 * j) =
        s ^ m * ∑ j ∈ Finset.range (m + 1),
          ((m + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [s]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.choose_self]
    apply mul_left_cancel₀ h5ne
    have h1 := sqrt5_mul_fib_eq k
    have h3 := sqrt5_mul_fib_eq (3 * k)
    have hL := lucasNumber_eq_pow_add k
    have hprod : phi ^ k * psi ^ k = (-1 : ℝ) ^ k := by rw [← mul_pow, phi_mul_psi]
    rw [show (2 * 1 + 1) * k = 3 * k by ring, h3,
      show √5 * ((Nat.fib k : ℝ) * (((-1 : ℝ) ^ (k + 1) +
        (-1 : ℝ) ^ ((k + 1) * 2) * (lucasNumber k : ℝ) ^ 2))) =
        (√5 * (Nat.fib k : ℝ)) * ((-1 : ℝ) ^ (k + 1) +
          ((-1 : ℝ) ^ (k + 1)) ^ 2 * (lucasNumber k : ℝ) ^ 2) by
        rw [pow_mul]; ring,
      h1, hL]
    have hsq1 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := hs2
    rw [hsq1, one_mul, show 3 * k = k * 3 by ring, pow_mul, pow_mul, pow_succ (-1 : ℝ) k]
    linear_combination (phi ^ k - psi ^ k) * hprod
  | more m ih₀ ih₁ =>
    rw [hrew (m + 2), chebyshev_sum_rec m (s * (lucasNumber k : ℝ) ^ 2)]
    rw [hrew m] at ih₀
    rw [hrew (m + 1)] at ih₁
    have h2t : (2 + s * (lucasNumber k : ℝ) ^ 2) * s = (lucasNumber (2 * k) : ℝ) := by
      rw [hLk2]; linear_combination (lucasNumber k : ℝ) ^ 2 * hs2
    have hrec := hFrec m
    have hs_step : s ^ (m + 2) = s ^ m := by rw [pow_add, hs2, mul_one]
    have hs_step1 : s ^ (m + 2) = s * s ^ (m + 1) := by rw [pow_succ']
    linear_combination
      (Nat.fib k : ℝ) * (∑ j ∈ Finset.range (m + 2),
        ((m + 1 + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) *
        s ^ (m + 1) * h2t +
      (lucasNumber (2 * k) : ℝ) * ih₁ - ih₀ - hrec +
      (Nat.fib k : ℝ) * ((2 + s * (lucasNumber k : ℝ) ^ 2) *
        ∑ j ∈ Finset.range (m + 2),
          ((m + 1 + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) * hs_step1 -
      (Nat.fib k : ℝ) * (∑ j ∈ Finset.range (m + 1),
        ((m + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) * hs_step

/-- **Binomial sum with even powers of a Lucas number.** Let $F_m$ and $L_m$ denote the Fibonacci
and Lucas numbers. For all natural numbers $k$ and $n$,
$$
F_k^3 \sum_{j=0}^{n} (-1)^{(k+1)(n+j)}\, j \binom{n+j}{2j} L_k^{2j}
= \frac{1}{10} \left((2n+1) F_{2k} L_{(2n+1)k} - F_{(2n+1)k} L_k^2\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 5
(`jis-2024-24.6.2-prop-5`). -/
public theorem fib_cube_mul_sum_choose_lucas_pow (k n : ℕ) :
    (Nat.fib k : ℝ) ^ 3 * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((k + 1) * (n + j)) * j * ((n + j).choose (2 * j) : ℝ) *
          (lucasNumber k : ℝ) ^ (2 * j) =
      1 / 10 * ((2 * n + 1) * (Nat.fib (2 * k) : ℝ) * (lucasNumber ((2 * n + 1) * k) : ℝ) -
        (Nat.fib ((2 * n + 1) * k) : ℝ) * (lucasNumber k : ℝ) ^ 2) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  let s : ℝ := (-1 : ℝ) ^ (k + 1)
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hF2k : (Nat.fib (2 * k) : ℝ) = (Nat.fib k : ℝ) * (lucasNumber k : ℝ) := by
    apply mul_left_cancel₀ h5ne
    have h1 := sqrt5_mul_fib_eq (2 * k)
    have h2 := sqrt5_mul_fib_eq k
    have hL := lucasNumber_eq_pow_add k
    rw [h1, show √5 * ((Nat.fib k : ℝ) * (lucasNumber k : ℝ)) =
      (√5 * (Nat.fib k : ℝ)) * (lucasNumber k : ℝ) by ring, h2, hL,
      show phi ^ (2 * k) = (phi ^ k) ^ 2 by rw [mul_comm, pow_mul],
      show psi ^ (2 * k) = (psi ^ k) ^ 2 by rw [mul_comm, pow_mul]]
    ring
  have hLk2 : (lucasNumber (2 * k) : ℝ) = (lucasNumber k : ℝ) ^ 2 + 2 * s := by
    rw [lucasNumber_eq_pow_add (2 * k), lucasNumber_eq_pow_add k]
    have hprod : (phi * psi) ^ k = (-1 : ℝ) ^ k := by rw [phi_mul_psi]
    have hs' : s = -((-1 : ℝ) ^ k) := by dsimp [s]; rw [pow_succ]; ring
    rw [show phi ^ (2 * k) = (phi ^ k) ^ 2 by rw [mul_comm, pow_mul],
      show psi ^ (2 * k) = (psi ^ k) ^ 2 by rw [mul_comm, pow_mul],
      hs', ← hprod, mul_pow]
    ring
  have hprod2k : phi ^ (2 * k) * psi ^ (2 * k) = 1 := by
    rw [← mul_pow, phi_mul_psi, pow_mul]; norm_num
  have hFrec : ∀ m : ℕ, (Nat.fib ((2 * (m + 2) + 1) * k) : ℝ) =
      (lucasNumber (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) -
        (Nat.fib ((2 * m + 1) * k) : ℝ) := by
    intro m
    apply mul_left_cancel₀ h5ne
    have h1 := sqrt5_mul_fib_eq ((2 * (m + 2) + 1) * k)
    have h2 := sqrt5_mul_fib_eq ((2 * (m + 1) + 1) * k)
    have h3 := sqrt5_mul_fib_eq ((2 * m + 1) * k)
    have hL := lucasNumber_eq_pow_add (2 * k)
    have hp1 : (2 * (m + 2) + 1) * k = (2 * (m + 1) + 1) * k + 2 * k := by ring
    have hp2 : (2 * (m + 1) + 1) * k = (2 * m + 1) * k + 2 * k := by ring
    rw [mul_sub, h1, show √5 * ((lucasNumber (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ)) =
      (lucasNumber (2 * k) : ℝ) * (√5 * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ)) by ring, h2, h3,
      hL, hp1, pow_add, pow_add, hp2, pow_add, pow_add]
    linear_combination -(phi ^ ((2 * m + 1) * k) - psi ^ ((2 * m + 1) * k)) * hprod2k
  have hLrec : ∀ m : ℕ, (lucasNumber ((2 * (m + 2) + 1) * k) : ℝ) =
      (lucasNumber (2 * k) : ℝ) * (lucasNumber ((2 * (m + 1) + 1) * k) : ℝ) -
        (lucasNumber ((2 * m + 1) * k) : ℝ) := by
    intro m
    rw [lucasNumber_eq_pow_add, lucasNumber_eq_pow_add, lucasNumber_eq_pow_add,
      lucasNumber_eq_pow_add]
    have hp1 : (2 * (m + 2) + 1) * k = (2 * (m + 1) + 1) * k + 2 * k := by ring
    have hp2 : (2 * (m + 1) + 1) * k = (2 * m + 1) * k + 2 * k := by ring
    rw [hp1, pow_add, pow_add, hp2, pow_add, pow_add]
    linear_combination -(phi ^ ((2 * m + 1) * k) + psi ^ ((2 * m + 1) * k)) * hprod2k
  have hLdiff : ∀ m : ℕ,
      (lucasNumber ((2 * (m + 2) + 1) * k) : ℝ) - (lucasNumber ((2 * m + 1) * k) : ℝ) =
        5 * (Nat.fib (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) := by
    intro m
    have h1 := sqrt5_mul_fib_eq (2 * k)
    have h2 := sqrt5_mul_fib_eq ((2 * (m + 1) + 1) * k)
    have hL1 := lucasNumber_eq_pow_add ((2 * (m + 2) + 1) * k)
    have hL2 := lucasNumber_eq_pow_add ((2 * m + 1) * k)
    have hp1 : (2 * (m + 2) + 1) * k = (2 * (m + 1) + 1) * k + 2 * k := by ring
    have hp2 : (2 * (m + 1) + 1) * k = (2 * m + 1) * k + 2 * k := by ring
    have hprodF : (√5 * (Nat.fib (2 * k) : ℝ)) * (√5 * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ)) =
        5 * (Nat.fib (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) := by
      linear_combination (Nat.fib (2 * k) : ℝ) * (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) * h5
    rw [← hprodF, h1, h2, hL1, hL2, hp1, pow_add, pow_add, hp2, pow_add, pow_add]
    linear_combination (phi ^ ((2 * m + 1) * k) + psi ^ ((2 * m + 1) * k)) * hprod2k
  have hrewQ : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ ((k + 1) * (m + j)) * j * ((m + j).choose (2 * j) : ℝ) *
            (lucasNumber k : ℝ) ^ (2 * j) =
        s ^ m * ∑ j ∈ Finset.range (m + 1),
          (j : ℝ) * ((m + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [s]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have hrewP : ∀ m : ℕ,
      (Nat.fib k : ℝ) * (s ^ m * ∑ j ∈ Finset.range (m + 1),
          ((m + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) =
        (Nat.fib ((2 * m + 1) * k) : ℝ) := by
    intro m
    rw [← fib_mul_chebyshev_sum_eq k m]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [s]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, Nat.zero_add, one_mul]
    rw [hF2k]; ring
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_one, Nat.choose_self, mul_one]
    have hs_sq : (-1 : ℝ) ^ ((k + 1) * (1 + 1)) = 1 := by
      rw [show (k + 1) * (1 + 1) = (k + 1) * 2 by ring, pow_mul]; exact hs2
    rw [hs_sq, one_mul, hF2k, show (2 * 1 + 1) * k = 3 * k by ring]
    have hF3 : (Nat.fib (3 * k) : ℝ) = (Nat.fib k : ℝ) * ((lucasNumber k : ℝ) ^ 2 + s) := by
      have h := fib_mul_chebyshev_sum_eq k 1
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, Nat.choose_self] at h
      rw [show (2 * 1 + 1) * k = 3 * k by ring] at h
      rw [← h, show (k + 1) * (1 + 1) = (k + 1) * 2 by ring, pow_mul]
      dsimp [s]; rw [hs2]; ring
    have hL3 : (lucasNumber (3 * k) : ℝ) =
        (lucasNumber k : ℝ) * ((lucasNumber k : ℝ) ^ 2 + 3 * s) := by
      rw [lucasNumber_eq_pow_add (3 * k), lucasNumber_eq_pow_add k]
      have hprod : (phi * psi) ^ k = (-1 : ℝ) ^ k := by rw [phi_mul_psi]
      have hs' : s = -((-1 : ℝ) ^ k) := by dsimp [s]; rw [pow_succ]; ring
      rw [show phi ^ (3 * k) = (phi ^ k) ^ 3 by rw [mul_comm, pow_mul],
        show psi ^ (3 * k) = (psi ^ k) ^ 3 by rw [mul_comm, pow_mul], hs', ← hprod, mul_pow]
      ring
    have h5F2 : 5 * (Nat.fib k : ℝ) ^ 2 = (lucasNumber k : ℝ) ^ 2 + 4 * s := by
      have h1 := sqrt5_mul_fib_eq k
      have hL := lucasNumber_eq_pow_add k
      have hprod : (phi * psi) ^ k = (-1 : ℝ) ^ k := by rw [phi_mul_psi]
      have hs' : s = -((-1 : ℝ) ^ k) := by dsimp [s]; rw [pow_succ]; ring
      rw [mul_pow] at hprod
      have hsq : (√5 * (Nat.fib k : ℝ)) ^ 2 = 5 * (Nat.fib k : ℝ) ^ 2 := by
        linear_combination (Nat.fib k : ℝ) ^ 2 * h5
      rw [← hsq, h1, hL, hs']
      linear_combination -4 * hprod
    rw [hF3, hL3]
    linear_combination (Nat.fib k : ℝ) * (lucasNumber k : ℝ) ^ 2 / 5 * h5F2
  | more m ih₀ ih₁ =>
    rw [hrewQ (m + 2), chebyshev_weighted_sum_rec m (s * (lucasNumber k : ℝ) ^ 2)]
    rw [hrewQ m] at ih₀
    rw [hrewQ (m + 1)] at ih₁
    have hP := hrewP (m + 1)
    have h2t : (2 + s * (lucasNumber k : ℝ) ^ 2) * s = (lucasNumber (2 * k) : ℝ) := by
      rw [hLk2]; linear_combination (lucasNumber k : ℝ) ^ 2 * hs2
    have hs_step : s ^ (m + 2) = s ^ m := by rw [pow_add, hs2, mul_one]
    have hs_step1 : s ^ (m + 2) = s * s ^ (m + 1) := by rw [pow_succ']
    have hs_step2 : s ^ (m + 2) * s = s ^ (m + 1) := by
      rw [pow_succ, mul_assoc, ← sq, hs2, mul_one]
    have hF := hFrec m
    have hL := hLrec m
    have hLd := hLdiff m
    push_cast at ih₁ ⊢
    linear_combination
      (Nat.fib k : ℝ) ^ 3 * (∑ j ∈ Finset.range (m + 2),
        (j : ℝ) * ((m + 1 + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) *
        s ^ (m + 1) * h2t +
      (lucasNumber (2 * k) : ℝ) * ih₁ - ih₀ +
      (Nat.fib k : ℝ) ^ 2 * (lucasNumber k : ℝ) ^ 2 * hP +
      (Nat.fib k : ℝ) ^ 3 * ((2 + s * (lucasNumber k : ℝ) ^ 2) *
        ∑ j ∈ Finset.range (m + 2),
          (j : ℝ) * ((m + 1 + j).choose (2 * j) : ℝ) *
            (s * (lucasNumber k : ℝ) ^ 2) ^ j) * hs_step1 -
      (Nat.fib k : ℝ) ^ 3 * (∑ j ∈ Finset.range (m + 1),
        (j : ℝ) * ((m + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) * hs_step +
      (Nat.fib k : ℝ) ^ 3 * (lucasNumber k : ℝ) ^ 2 * (∑ j ∈ Finset.range (m + 2),
        ((m + 1 + j).choose (2 * j) : ℝ) * (s * (lucasNumber k : ℝ) ^ 2) ^ j) * hs_step2 +
      (lucasNumber k : ℝ) ^ 2 / 10 * hF -
      (2 * (m : ℝ) + 3) * (Nat.fib (2 * k) : ℝ) / 10 * hL -
      (Nat.fib (2 * k) : ℝ) / 5 * hLd -
      ((Nat.fib (2 * k) : ℝ) + (Nat.fib k : ℝ) * (lucasNumber k : ℝ)) *
        (Nat.fib ((2 * (m + 1) + 1) * k) : ℝ) * hF2k

private theorem fib_pos_of_pos {m : ℕ} (hm : 0 < m) : (0 : ℝ) < (Nat.fib m : ℝ) := by
  exact_mod_cast Nat.fib_pos.mpr hm

private theorem lucasNumber_pos (m : ℕ) : (0 : ℝ) < (lucasNumber m : ℝ) := by
  have h : 0 < lucasNumber m := by
    induction m using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ih₀ ih₁ => rw [lucasNumber_add_two]; omega
  exact_mod_cast h

private theorem fib_step_poly (n : ℕ) :
    let a : ℝ := (Nat.fib (n + 1) : ℝ)
    let b : ℝ := (Nat.fib (n + 2) : ℝ)
    (Nat.fib (n + 3) : ℝ) = a + b ∧
      (Nat.fib (n + 4) : ℝ) = a + 2 * b ∧
      (Nat.fib (n + 5) : ℝ) = 2 * a + 3 * b ∧
      (Nat.fib (2 * n + 3) : ℝ) = a ^ 2 + b ^ 2 ∧
      (Nat.fib (2 * n + 6) : ℝ) = (a + b) * (a + 3 * b) ∧
      (Nat.fib (2 * n + 9) : ℝ) = (a + 2 * b) ^ 2 + (2 * a + 3 * b) ^ 2 := by
  intro a b
  have h3 : (Nat.fib (n + 3) : ℝ) = a + b := by
    rw [show n + 3 = (n + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring
  have h4 : (Nat.fib (n + 4) : ℝ) = a + 2 * b := by
    rw [show n + 4 = (n + 2) + 2 by omega, Nat.fib_add_two]; push_cast; linarith
  have h5 : (Nat.fib (n + 5) : ℝ) = 2 * a + 3 * b := by
    rw [show n + 5 = (n + 3) + 2 by omega, Nat.fib_add_two]; push_cast; linarith
  have h2m1 : ∀ m : ℕ, (Nat.fib (2 * m + 1) : ℝ) =
      (Nat.fib m : ℝ) ^ 2 + (Nat.fib (m + 1) : ℝ) ^ 2 := by
    intro m
    have h := Nat.fib_add m m
    rw [show m + m + 1 = 2 * m + 1 by omega] at h
    have h' : (Nat.fib (2 * m + 1) : ℝ) =
        (Nat.fib m : ℝ) * (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) * (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast h
    linarith [sq (Nat.fib m : ℝ), sq (Nat.fib (m + 1) : ℝ)]
  have h2m : ∀ m : ℕ, (Nat.fib (2 * (m + 1)) : ℝ) =
      (Nat.fib (m + 1) : ℝ) * (2 * (Nat.fib (m + 2) : ℝ) - (Nat.fib (m + 1) : ℝ)) := by
    intro m
    have h := Nat.fib_add (m + 1) m
    rw [show m + 1 + m + 1 = 2 * (m + 1) by omega] at h
    have hf : (Nat.fib (m + 2) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib m : ℝ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h' : (Nat.fib (2 * (m + 1)) : ℝ) =
        (Nat.fib (m + 1) : ℝ) * (Nat.fib m : ℝ) +
          (Nat.fib (m + 2) : ℝ) * (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast h
    linear_combination h' - (Nat.fib (m + 1) : ℝ) * hf
  refine ⟨h3, h4, h5, ?_, ?_, ?_⟩
  · simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using h2m1 (n + 1)
  · have h := h2m (n + 2)
    rw [show 2 * (n + 2 + 1) = 2 * n + 6 by omega, h3, h4] at h
    linarith
  · have h := h2m1 (n + 4)
    rw [show 2 * (n + 4) + 1 = 2 * n + 9 by omega, h4, h5] at h
    exact h

private theorem fib_cassini_sq (n : ℕ) :
    ((Nat.fib (n + 1) : ℝ) ^ 2 + (Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ) -
      (Nat.fib (n + 2) : ℝ) ^ 2) ^ 2 = 1 := by
  have hc : ∀ m : ℕ, (Nat.fib m : ℝ) ^ 2 + (Nat.fib m : ℝ) * (Nat.fib (m + 1) : ℝ) -
      (Nat.fib (m + 1) : ℝ) ^ 2 = (-1 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.fib_add_two]
      push_cast
      rw [pow_succ]
      linear_combination -ih
  rw [hc (n + 1), ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Alternating Fibonacci and Lucas sums from the Gelin–Cesàro identity.** Let $F_m$ and $L_m$
denote the Fibonacci and Lucas numbers. For every natural number $n$,
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} F_{k+2}^2 F_{2k+4}}{F_{k+2}^4 - 1}
= \frac{5}{6} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{F_{n+1} F_{n+2}} -
\frac{F_{2n+5}}{F_{n+2} F_{n+3}} + \frac{F_{2n+7}}{F_{n+3} F_{n+4}}\right)
$$
and
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} L_{k+2}^2 F_{2k+4}}{L_{k+2}^4 - 25}
= \frac{5}{14} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{L_{n+1} L_{n+2}} -
\frac{F_{2n+5}}{L_{n+2} L_{n+3}} + \frac{F_{2n+7}}{L_{n+3} L_{n+4}}\right).
$$

The source's limiting cases are not included: the absolute values of the summands tend to
$\sqrt{5}$ and $1/\sqrt{5}$, so the summands do not tend to $0$ and neither series converges.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 10
(`jis-2024-24.6.2-prop-10`). -/
public theorem alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.fib (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 4 - 1) =
        5 / 6 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) / ((Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) / ((Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ))) ∧
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (lucasNumber (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((lucasNumber (k + 2) : ℝ) ^ 4 - 25) =
        5 / 14 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) /
              ((lucasNumber (n + 1) : ℝ) * (lucasNumber (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) /
              ((lucasNumber (n + 2) : ℝ) * (lucasNumber (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) /
              ((lucasNumber (n + 3) : ℝ) * (lucasNumber (n + 4) : ℝ))) := by
  constructor
  · induction n with
    | zero =>
      rw [show Finset.Icc 1 (0 : ℕ) = ∅ from by decide, Finset.sum_empty]
      norm_num [Nat.fib]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]
      have hf1 : (Nat.fib (n + 1) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
      have hf2 : (Nat.fib (n + 2) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
      have hf4 : (Nat.fib (n + 4) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
      have hf5 : (Nat.fib (n + 5) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
      have hf3_ge : (2 : ℝ) ≤ (Nat.fib (n + 3) : ℝ) := by
        have h : Nat.fib 3 ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
        exact_mod_cast h
      have hden : (Nat.fib (n + 3) : ℝ) ^ 4 - 1 ≠ 0 := by
        have hpow : (2 : ℝ) ^ 4 ≤ (Nat.fib (n + 3) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hf3_ge 4
        linarith
      obtain ⟨h3, h4, h5, h23, h26, h29⟩ := fib_step_poly n
      have hcas := fib_cassini_sq n
      have htele :
          2 * (Nat.fib (n + 3) : ℝ) ^ 2 * (Nat.fib (2 * n + 6) : ℝ) /
              ((Nat.fib (n + 3) : ℝ) ^ 4 - 1) =
            (Nat.fib (2 * n + 3) : ℝ) / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) +
              (Nat.fib (2 * n + 9) : ℝ) / ((Nat.fib (n + 4) : ℝ) * (Nat.fib (n + 5) : ℝ)) := by
        field_simp [hden, hf1, hf2, hf4, hf5]
        rw [h3, h4, h5, h23, h26, h29]
        set a : ℝ := (Nat.fib (n + 1) : ℝ)
        set b : ℝ := (Nat.fib (n + 2) : ℝ)
        linear_combination -((a ^ 2 + b ^ 2) * ((a + 2 * b) * (2 * a + 3 * b)) +
          ((a + 2 * b) ^ 2 + (2 * a + 3 * b) ^ 2) * (a * b)) * hcas
      have e1 : 2 * (n + 1) + 4 = 2 * n + 6 := by omega
      have e2 : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
      have e3 : 2 * (n + 1) + 5 = 2 * n + 7 := by omega
      have e4 : 2 * (n + 1) + 7 = 2 * n + 9 := by omega
      have e5 : n + 1 + 2 = n + 3 := by omega
      have e6 : n + 1 + 3 = n + 4 := by omega
      have e7 : n + 1 + 4 = n + 5 := by omega
      have e8 : n + 1 + 1 = n + 2 := by omega
      rw [e1, e2, e3, e4, e5, e6, e7, e8, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
      linear_combination (-1 : ℝ) ^ n / 2 * htele
  · induction n with
    | zero =>
      rw [show Finset.Icc 1 (0 : ℕ) = ∅ from by decide, Finset.sum_empty]
      norm_num [Nat.fib, lucasNumber]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]
      have hL1 : (lucasNumber (n + 1) : ℝ) ≠ 0 := (lucasNumber_pos _).ne'
      have hL2 : (lucasNumber (n + 2) : ℝ) ≠ 0 := (lucasNumber_pos _).ne'
      have hL4 : (lucasNumber (n + 4) : ℝ) ≠ 0 := (lucasNumber_pos _).ne'
      have hL5 : (lucasNumber (n + 5) : ℝ) ≠ 0 := (lucasNumber_pos _).ne'
      have hL3_ge : (4 : ℝ) ≤ (lucasNumber (n + 3) : ℝ) := by
        have h : 4 ≤ lucasNumber (n + 3) := by
          have hstep : ∀ m : ℕ, 4 ≤ lucasNumber (m + 3) := by
            intro m
            induction m with
            | zero => decide
            | succ m ihm =>
              rw [show m + 1 + 3 = (m + 2) + 2 by omega, lucasNumber_add_two,
                show m + 2 + 1 = m + 3 by omega]
              omega
          exact hstep n
        exact_mod_cast h
      have hden : (lucasNumber (n + 3) : ℝ) ^ 4 - 25 ≠ 0 := by
        have hpow : (4 : ℝ) ^ 4 ≤ (lucasNumber (n + 3) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hL3_ge 4
        linarith
      obtain ⟨h3, h4, h5, h23, h26, h29⟩ := fib_step_poly n
      have hcas := fib_cassini_sq n
      have hL_eq : ∀ m : ℕ, (lucasNumber (m + 1) : ℝ) =
          2 * (Nat.fib (m + 2) : ℝ) - (Nat.fib (m + 1) : ℝ) := by
        intro m
        have h := lucasNumber_add_one_eq_fib_add_fib m
        have hf : (Nat.fib (m + 2) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib m : ℝ) := by
          rw [Nat.fib_add_two]; push_cast; ring
        have h' : (lucasNumber (m + 1) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 2) : ℝ) := by
          exact_mod_cast h
        linarith
      have hL1p : (lucasNumber (n + 1) : ℝ) =
          2 * (Nat.fib (n + 2) : ℝ) - (Nat.fib (n + 1) : ℝ) := hL_eq n
      have hL2p : (lucasNumber (n + 2) : ℝ) =
          2 * (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ) := by
        rw [hL_eq (n + 1), h3]; ring
      have hL3p : (lucasNumber (n + 3) : ℝ) =
          (Nat.fib (n + 1) : ℝ) + 3 * (Nat.fib (n + 2) : ℝ) := by
        rw [hL_eq (n + 2), h3, h4]; ring
      have hL4p : (lucasNumber (n + 4) : ℝ) =
          3 * (Nat.fib (n + 1) : ℝ) + 4 * (Nat.fib (n + 2) : ℝ) := by
        rw [hL_eq (n + 3), h4, h5]; ring
      have hL5p : (lucasNumber (n + 5) : ℝ) =
          4 * (Nat.fib (n + 1) : ℝ) + 7 * (Nat.fib (n + 2) : ℝ) := by
        rw [show n + 5 = (n + 3) + 2 by omega, lucasNumber_add_two]; push_cast; linarith
      have htele :
          2 * (lucasNumber (n + 3) : ℝ) ^ 2 * (Nat.fib (2 * n + 6) : ℝ) /
              ((lucasNumber (n + 3) : ℝ) ^ 4 - 25) =
            (Nat.fib (2 * n + 3) : ℝ) /
                ((lucasNumber (n + 1) : ℝ) * (lucasNumber (n + 2) : ℝ)) +
              (Nat.fib (2 * n + 9) : ℝ) /
                ((lucasNumber (n + 4) : ℝ) * (lucasNumber (n + 5) : ℝ)) := by
        field_simp [hden, hL1, hL2, hL4, hL5]
        rw [hL1p, hL2p, hL3p, hL4p, hL5p, h23, h26, h29]
        set a : ℝ := (Nat.fib (n + 1) : ℝ)
        set b : ℝ := (Nat.fib (n + 2) : ℝ)
        linear_combination -25 * ((a ^ 2 + b ^ 2) * ((3 * a + 4 * b) * (4 * a + 7 * b)) +
          ((a + 2 * b) ^ 2 + (2 * a + 3 * b) ^ 2) * ((2 * b - a) * (2 * a + b))) * hcas
      have e1 : 2 * (n + 1) + 4 = 2 * n + 6 := by omega
      have e2 : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
      have e3 : 2 * (n + 1) + 5 = 2 * n + 7 := by omega
      have e4 : 2 * (n + 1) + 7 = 2 * n + 9 := by omega
      have e5 : n + 1 + 2 = n + 3 := by omega
      have e6 : n + 1 + 3 = n + 4 := by omega
      have e7 : n + 1 + 4 = n + 5 := by omega
      have e8 : n + 1 + 1 = n + 2 := by omega
      rw [e1, e2, e3, e4, e5, e6, e7, e8, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
      linear_combination (-1 : ℝ) ^ n / 2 * htele

/-- **Seed form of a Lucas-type product identity for two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all
integers $k$ and $r$,
$$
G_0 (H_{r+k} + H_{r+k-2}) + G_1 (H_{r+k+1} + H_{r+k-1}) =
G_r (H_k + H_{k-2}) + G_{r+1} (H_{k+1} + H_{k-1}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 29
(`jis-2024-24.6.2-prop-29`). -/
public theorem gibonacci_seed_lucas_like_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r : ℤ) :
    G 0 * (H (r + k) + H (r + k - 2)) + G 1 * (H (r + k + 1) + H (r + k - 1)) =
      G r * (H k + H (k - 2)) + G (r + 1) * (H (k + 1) + H (k - 1)) := by
  induction r using Int.induction_on generalizing k with
  | zero => simp
  | succ n ih =>
    have hstep := ih (k + 1)
    have hGn := hG (n : ℤ)
    have hHk := hH k
    have hHkm := hH (k - 2)
    have e1 : (n : ℤ) + (k + 1) = (n : ℤ) + 1 + k := by ring
    have e5 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    have e6 : k + 1 - 2 = k - 1 := by ring
    have e7 : k + 1 + 1 = k + 2 := by ring
    have e8 : k + 1 - 1 = k := by ring
    have e9 : k - 2 + 2 = k := by ring
    have e10 : k - 2 + 1 = k - 1 := by ring
    rw [e1, e6, e7, e8] at hstep
    rw [e9, e10] at hHkm
    rw [e5]
    linear_combination hstep + G ((n : ℤ) + 1) * hHk + G ((n : ℤ) + 1) * hHkm -
      (H (k + 1) + H (k - 1)) * hGn
  | pred n ih =>
    have hstep := ih (k - 1)
    have hGn := hG (-(n : ℤ) - 1)
    have hHk := hH (k - 1)
    have hHkm := hH (k - 3)
    have e1 : -(n : ℤ) + (k - 1) = -(n : ℤ) - 1 + k := by ring
    have e5 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    have e6 : -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 := by ring
    have e7 : k - 1 - 2 = k - 3 := by ring
    have e8 : k - 1 + 1 = k := by ring
    have e9 : k - 1 - 1 = k - 2 := by ring
    have e10 : k - 1 + 2 = k + 1 := by ring
    have e11 : k - 3 + 2 = k - 1 := by ring
    have e12 : k - 3 + 1 = k - 2 := by ring
    rw [e1, e7, e8, e9] at hstep
    rw [e5, e6] at hGn
    rw [e8, e10] at hHk
    rw [e11, e12] at hHkm
    rw [e5]
    linear_combination hstep - G (-(n : ℤ)) * hHk - G (-(n : ℤ)) * hHkm +
      (H k + H (k - 2)) * hGn

/-- **Real part of the derivative of the generalized Fibonacci function at integers.** Let $p$
be a real number and let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for
every integer $j$. Put $\delta = \sqrt{p^2 + 4}$, $\sigma = (p + \delta)/2$,
$\tau = (p - \delta)/2$, $A = W_1 - W_0 \tau$ and $B = W_1 - W_0 \sigma$. For an integer $m$,
define $w : \mathbb{R} \to \mathbb{C}$ by

$$
w(x) = \frac{A \sigma^x - B (-\tau)^x e^{i \pi (2m + 1) x}}{\delta}.
$$

Then for every integer $j$, $\operatorname{Re} w'(j) = (W_{j+1} + W_{j-1}) \ln \sigma / \delta$.

Since $\tau < 0$, $w(x)$ is $(A \sigma^x - B \tau^x)/\delta$ with $\tau^x$ read on the branch
$(-\tau)^x e^{i \pi (2m + 1) x}$; this is the generalized Fibonacci function of the journal text.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Theorem 15
(`jis-2024-24.6.2-thm-15`). -/
public theorem generalizedFibonacci_function_deriv_re
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) (m j : ℤ) :
    (deriv (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      (j : ℝ)).re =
      (W (j + 1) + W (j - 1)) / √(p ^ 2 + 4) * Real.log σ := by
  have hsq : (√(p ^ 2 + 4)) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hprod : σ * (-τ) = 1 := by
    rw [hσ, hτ]
    linear_combination hsq / 4
  have habs : |p| < √(p ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  have hσpos : 0 < σ := by
    rw [hσ]
    linarith [neg_abs_le p]
  have hτneg : τ < 0 := by
    rw [hτ]
    linarith [le_abs_self p]
  have hlog : Real.log (-τ) = -Real.log σ := by
    have h1 : Real.log (σ * (-τ)) = Real.log 1 := by rw [hprod]
    rw [Real.log_mul hσpos.ne' (neg_pos.mpr hτneg).ne', Real.log_one] at h1
    linarith
  have hd1 : HasDerivAt (fun x : ℝ => (((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ))
      ((((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) : ℝ) : ℂ)) (j : ℝ) :=
    ((Real.hasStrictDerivAt_const_rpow hσpos (j : ℝ)).hasDerivAt.const_mul
      (W 1 - W 0 * τ)).ofReal_comp
  have hd2 : HasDerivAt
      (fun x : ℝ => ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
        Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I))
      (((W 1 - W 0 * σ : ℝ) : ℂ) *
        ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I) *
          (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) (j : ℝ) := by
    have h := (hasDerivAt_neg_rpow_branch τ hτneg m (j : ℝ)).const_mul
      ((W 1 - W 0 * σ : ℝ) : ℂ)
    convert h using 1
    funext x
    ring
  have hd : HasDerivAt
      (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      (((((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) *
          ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) *
            Complex.exp (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I) *
            (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) / (√(p ^ 2 + 4) : ℝ))
      (j : ℝ) :=
    (hd1.sub hd2).div_const (√(p ^ 2 + 4) : ℂ)
  rw [hd.deriv]
  have hexp : Complex.exp (Real.pi * (2 * m + 1) * ((j : ℝ) : ℂ) * Complex.I) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * (2 * (m : ℂ) + 1) * ((j : ℝ) : ℂ) * Complex.I =
        (((2 * m + 1) * j : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hodd : ((-1 : ℂ) ^ ((2 * m + 1) * j)) = (-1 : ℂ) ^ j := by
      rw [zpow_mul]
      have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add_one₀ (by norm_num), zpow_mul]
        norm_num
      rw [h1]
    rw [hodd]
    simp
  rw [hexp]
  have hσj : σ ^ (j : ℝ) = σ ^ j := Real.rpow_intCast σ j
  have hτj : (-τ) ^ (j : ℝ) * (-1 : ℝ) ^ j = τ ^ j := by
    rw [Real.rpow_intCast, ← mul_zpow]
    ring_nf
  have hre :
      (((((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) *
          ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) * (((-1 : ℝ) ^ j : ℝ) : ℂ) *
            (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) /
        ((√(p ^ 2 + 4) : ℝ) : ℂ)).re =
      ((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) -
        (W 1 - W 0 * σ) * (((-τ) ^ (j : ℝ) * (-1 : ℝ) ^ j) * Real.log (-τ))) /
        √(p ^ 2 + 4) := by
    rw [Complex.div_ofReal_re]
    have hcoeff :
        (((W 1 - W 0 * σ : ℝ) : ℂ) *
          ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) * (((-1 : ℝ) ^ j : ℝ) : ℂ) *
            (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) =
          ((((W 1 - W 0 * σ) * (((-τ) ^ (j : ℝ) * (-1 : ℝ) ^ j)) : ℝ) : ℂ) *
            ((((Real.pi * (2 * (m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) +
              ((Real.log (-τ) : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hcoeff]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, zero_add]
    ring
  rw [hre, hσj, hτj, hlog]
  have hbinet := generalizedFibonacci_binet_add_eq_add W p hW σ τ hσ hτ j
  linear_combination hbinet * (Real.log σ / √(p ^ 2 + 4))

end

end MetaMathlibExt
