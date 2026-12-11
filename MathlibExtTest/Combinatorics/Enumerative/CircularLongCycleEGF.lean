/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CircularLongCycleEGF
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Excluding one- and two-cycles -/

open MetaMathlibExt PowerSeries

private noncomputable abbrev long : ℚ⟦X⟧ := subst
  (permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ 3 ≤ n) (1 : ℚ) 1)
  (exp ℚ)

private noncomputable abbrev allPerm : ℚ⟦X⟧ := permExcedanceCycleEGF (fun _ _ ↦ True) 1 1

private lemma coeff_all (n : ℕ) : coeff n allPerm = 1 := by
  rw [allPerm, coeff_permExcedanceCycleEGF]
  simp [Fintype.card_perm, smul_eq_mul, Nat.factorial_ne_zero]

private lemma all_inv : (1 - X) * allPerm = 1 := by
  ext n; cases n with
  | zero => simpa using coeff_all 0
  | succ n => simp [sub_mul, coeff_succ_X_mul, coeff_all]

-- Clearing the unrestricted series leaves the correction exp(-u-u²/2).
private lemma corrected : (1 - X) * long = subst (-(X + C (1 / 2) * X ^ 2)) (exp ℚ) := by
  have e := exp_circularRPlusPermEGF_eq (1 : ℚ) 2 (by decide)
  have h : long = allPerm * subst (-(X + C (1 / 2) * X ^ 2)) (exp ℚ) := by
    norm_num [long, allPerm, Nat.factorial, smul_eq_mul] at e ⊢; exact e
  rw [h, ← mul_assoc, all_inv, one_mul]

private lemma ode : (1 - X) * derivative long = X ^ 2 * long := by
  let P : ℚ⟦X⟧ := -(X + C (1 / 2) * X ^ 2)
  have hP : HasSubst P := HasSubst.of_constantCoeff_zero' (by simp [P])
  have der : derivative P = -(1 + X) := by
    have hhalf : C (R := ℚ) (1 / 2) + C (1 / 2) = 1 := by rw [← map_add]; norm_num
    simp [P, pow_two, Derivation.leibniz, smul_eq_mul]; simp only [one_div] at hhalf
    linear_combination X * hhalf
  have e := congrArg (derivative (R := ℚ)) corrected
  change derivative ((1 - X) * long) = derivative (subst P (exp ℚ)) at e
  rw [derivative_subst hP, derivative_exp, ← corrected, der] at e
  simp only [Derivation.leibniz, map_sub, derivative_one, derivative_X, smul_eq_mul] at e
  linear_combination e

private lemma rec (n : ℕ) :
    coeff (n + 3) long * (n + 3 : ℚ) = coeff (n + 2) long * (n + 2 : ℚ) + coeff n long := by
  have e := congrArg (coeff (n + 2)) ode
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
    coeff_X_pow_mul', ite_eq_left (show 2 ≤ n + 2 by omega), Nat.add_sub_cancel] at e
  push_cast at e; linarith

-- The first three admissible positive sizes have just a single long cycle. At size six,
-- the 120 six-cycles and 40 pairs of three-cycles both contribute, giving 160 / 6!.
example : coeff 0 long = 1 ∧ coeff 1 long = 0 ∧ coeff 2 long = 0 ∧
    coeff 3 long = 1 / 3 ∧ coeff 4 long = 1 / 4 ∧ coeff 5 long = 1 / 5 ∧ coeff 6 long = 2 / 9 := by
  have h0 := congrArg constantCoeff corrected
  rw [constantCoeff_eq (subst _ _), constantCoeff_subst_of_constantCoeff_zero
    (show MvPowerSeries.constantCoeff (-(X + C (1 / 2) * X ^ 2) : ℚ⟦X⟧) = 0 by
      rw [← constantCoeff_eq]; simp)] at h0
  simp at h0
  have h1 := congrArg (coeff 0) ode
  have h2 := congrArg (coeff 1) ode
  simp [sub_mul, coeff_derivative, coeff_succ_X_mul, coeff_X_pow_mul'] at h1 h2
  have e0 := rec 0; have e1 := rec 1; have e2 := rec 2; have e3 := rec 3
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h1
  norm_num at e0 e1 e2 e3 h1 h2
  exact ⟨by simpa using h0, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

-- At excedance weight −1 the two oriented three-cycles have opposite signs.
-- Hence changing the cutoff from two to three leaves the whole exponential unchanged.
example :
    let T := fun r : ℕ ↦ permExcedanceCycleEGF
      (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) (-1 : ℚ) 1
    subst (T 2) (exp ℚ) = subst (T 3) (exp ℚ) := by
  intro T
  have h : (∑ σ : Equiv.Perm (Fin 2), (-1 : ℚ) ^ excedanceCount 2 σ) = 0 := by
    exact_mod_cast (show (∑ σ : Equiv.Perm (Fin 2), (-1 : ℤ) ^ excedanceCount 2 σ) = 0 by decide)
  dsimp only [T]
  rw [exp_circularRPlusPermEGF_eq _ 2 (by decide), exp_circularRPlusPermEGF_eq _ 3 (by decide)]
  simp only [show Finset.Icc 1 (3 - 1) = insert 2 {1} by decide,
    show Finset.Icc 1 (2 - 1) = {1} by decide,
    Finset.sum_insert (by decide : 2 ∉ ({1} : Finset ℕ)), Finset.sum_singleton, h,
    mul_zero, smul_zero, map_zero, zero_mul, zero_add]
