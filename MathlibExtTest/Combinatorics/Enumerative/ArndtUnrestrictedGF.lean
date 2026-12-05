/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.ArndtUnrestrictedGF

open MetaMathlibExt PowerSeries

private noncomputable abbrev A := arndtGF (fun _ => True)
private noncomputable abbrev D : PowerSeries (Polynomial ℤ) :=
  (1 - X) * (1 - X ^ 2) - C (Polynomial.X ^ 2) * X ^ 3

-- At weight six, the two pairs are (5,1) and (4,2); four triples and one quadruple also occur.
example : (coeff 6 A).coeff 2 = 2 ∧ (coeff 6 A).coeff 3 = 4 ∧ (coeff 6 A).coeff 4 = 1 := by
  rw [coeff_arndtGF]
  simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite,
    Finset.sum_ite_eq, arndtCompositionCount_univ_two, arndtCompositionCount_six_three,
    arndtCompositionCount_six_four]

private theorem eval_coeff_A (n : ℕ) (hn : 1 ≤ n) : (coeff n A).eval 1 = (Nat.fib n : ℤ) := by
  rw [coeff_arndtGF, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_natCast_mul, Polynomial.eval_X_pow, one_pow, mul_one,
    ← Nat.cast_sum, arndtComposition_total_eq_fib.2 n hn]

private theorem coeff_six_mul_denominator (p : Polynomial ℤ) :
    coeff 6 (A * ((1 - X) * (1 - X ^ 2) - C p * X ^ 3)) =
      coeff 6 A - coeff 5 A - coeff 4 A + coeff 3 A - p * coeff 3 A := by
  have hmul : A * ((1 - X) * (1 - X ^ 2) - C p * X ^ 3) =
      A - A * X - A * X ^ 2 + A * X ^ 3 - C p * (A * X ^ 3) := by ring
  have hx : coeff 6 (A * X) = coeff 5 A := by
    simpa only [pow_one] using coeff_mul_X_pow A 1 5
  rw [hmul]
  simp only [map_sub, map_add, hx, coeff_C_mul, coeff_mul_X_pow A 2 4, coeff_mul_X_pow A 3 3]

-- At y = 1 the degree-six coefficient vanishes: 8 - 5 - 3 + 2 - 2 = 0.
example : (coeff 6 (A * D)).eval 1 = 0 := by
  unfold D
  rw [coeff_six_mul_denominator]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X_pow,
    one_pow, one_mul]
  rw [eval_coeff_A 6 (by decide), eval_coeff_A 5 (by decide), eval_coeff_A 4 (by decide),
    eval_coeff_A 3 (by decide)]
  decide

-- At weight six the y⁴ term cancels: the four-part composition (2,1,2,1) contributes one,
-- and the y² shift of the weight-three pair (2,1) subtracts one. The shift matters here.
example : (coeff 6 (A * D)).coeff 4 = 0 := by
  have hshort (n : ℕ) (hn : n < 6) : (coeff n A).coeff 4 = 0 := by
    rw [RestrictedArndt.coeff_coeff_arndtGF]
    have hcount : arndtCompositionCount (fun _ => True) n (2 + 2) = 0 := by
      rw [arndtCompositionCount_add_two]
      apply Finset.sum_eq_zero
      intro p hp
      have h := Finset.mem_antidiagonal.mp hp
      rw [arndtCompositionCount_univ_two]
      by_cases hs : p.1 < 3
      · rw [show (p.1 - 1) / 2 = 0 by omega, zero_mul]
      · rw [show (p.2 - 1) / 2 = 0 by omega, mul_zero]
    exact_mod_cast hcount
  unfold D
  simp only [coeff_six_mul_denominator, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul (coeff 3 A) 2 2]
  rw [hshort 5 (by decide), hshort 4 (by decide), hshort 3 (by decide)]
  norm_num [RestrictedArndt.coeff_coeff_arndtGF, arndtCompositionCount_six_four,
    arndtCompositionCount_univ_two]

-- The public identity gives the same cancellation before specializing y, in all y-degrees.
example : coeff 6 (A * D) = 0 := by
  rw [arndtGF_univ_mul]
  have h : (1 - X + C (Polynomial.X : Polynomial ℤ) * X) * (1 - X ^ 2) =
      1 - X - X ^ 2 + X ^ 3 + C Polynomial.X * X - C Polynomial.X * X ^ 3 := by ring
  rw [h]
  simp [coeff_X, coeff_C_mul]
