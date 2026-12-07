/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Henderson's relationship-matrix factorization

Henderson's factorization of the tabular relationship matrix and strict positivity of its
diagonal, for the pedigree, tabular relationship matrix, Mendelian sampling variances and
parent-average matrix of `Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum`.

Sources: C. R. Henderson, "A simple method for computing the inverse of a numerator relationship
matrix used in prediction of breeding values", Biometrics 32 (1976) 69–83; the `L D Lᵀ` form as
presented in course notes on Henderson's rules (secondary source; the primary was not read
locally).
-/


@[expose] public section

namespace Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl

open Matrix
open WantedExt.Biology.StatisticalGenetics.HendersonInverseWanted
open WantedExt.Biology.StatisticalGenetics.HendersonInverseWanted.Pedigree

variable {n : ℕ} (ped : Pedigree n)

private theorem symm_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsSymm) (i j : Fin n) : A i j = A j i := by
  exact congrFun (congrFun h j) i

private theorem entry_lt_two {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) (i j : Fin n) :
    A i j < 2 := by
  induction hk : max i.val j.val using Nat.strong_induction_on generalizing i j with
  | _ k ih =>
    have prior (a b : Fin n) (ha : a.val < k) (hb : b.val < k) : A a b < 2 :=
      ih (max a.val b.val) (max_lt ha hb) a b rfl
    have upper (a b : Fin n) (hab : a < b) (hb : b.val = k) : A a b < 2 := by
      have pa (p : Option (Fin n)) (hp : ∀ c, p = some c → c < b) :
          parentEntry A a p < 2 := by
        cases p with
        | none => norm_num [parentEntry]
        | some c =>
          exact prior a c (by simpa [Fin.lt_def, hb] using hab)
            (by simpa [Fin.lt_def, hb] using hp c rfl)
      have hs := pa (ped.sire b) (ped.sire_lt b)
      have hd := pa (ped.dam b) (ped.dam_lt b)
      rw [hA.2.2 a b hab]
      linarith
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact upper i j hij (by omega)
    · rw [hA.2.1 i]
      cases hs : ped.sire i <;> cases hd : ped.dam i
      all_goals simp only [inbreeding, hs, hd]
      all_goals try norm_num
      rename_i s d
      have hsd := prior s d (by have := ped.sire_lt i s hs; omega)
        (by have := ped.dam_lt i d hd; omega)
      linarith
    · rw [symm_entry hA.1 i j]
      exact upper j i hji (by omega)

private theorem variance_pos {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) (i : Fin n) :
    0 < ped.mendelianVar A i := by
  have hf (p : Fin n) : ped.inbreeding A p < 1 := by
    have hd := hA.2.1 p
    have hb := entry_lt_two ped A hA p p
    linarith
  cases hs : ped.sire i <;> cases hd : ped.dam i
  all_goals simp only [mendelianVar, hs, hd]
  · norm_num
  · rename_i d; have := hf d; linarith
  · rename_i s; have := hf s; linarith
  · rename_i s d; have := hf s; have := hf d; linarith

private theorem right_residual {n : ℕ} (ped : Pedigree n)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * (1 - ped.parentMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j =
      M i j - (parentEntry M i (ped.sire j) + parentEntry M i (ped.dam j)) / 2 := by
  rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, parentMatrix,
    mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
  cases hs : ped.sire j <;> cases hd : ped.dam j
  all_goals simp [parentEntry, eq_comm]
  all_goals ring

private theorem left_residual {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) (i j : Fin n) :
    ((1 - ped.parentMatrix) * A) i j =
      A i j - (parentEntry A j (ped.sire i) + parentEntry A j (ped.dam i)) / 2 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, parentMatrix,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, symm_entry hA.1]
  cases hs : ped.sire i <;> cases hd : ped.dam i
  all_goals simp [parentEntry, eq_comm]
  all_goals ring

private theorem left_residual_zero {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A)
    (i j : Fin n) (hji : j < i) : ((1 - ped.parentMatrix) * A) i j = 0 := by
  rw [left_residual ped A hA, symm_entry hA.1 i j, hA.2.2 j i hji]
  ring

private theorem residual_diag {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) (i : Fin n) :
    ((1 - ped.parentMatrix) * A) i i = ped.mendelianVar A i := by
  rw [left_residual ped A hA]
  cases hs : ped.sire i <;> cases hd : ped.dam i
  · simp [parentEntry, hs, hd, mendelianVar, hA.2.1, inbreeding]
  · rename_i d
    have hi := hA.2.1 i
    have hp := hA.2.2 d i (ped.dam_lt i d hd)
    simp only [inbreeding, hs, hd, parentEntry] at hi hp
    simp only [parentEntry, hs, hd, mendelianVar]
    rw [symm_entry hA.1 i d, hp, hi, hA.2.1 d]
    ring
  · rename_i s
    have hi := hA.2.1 i
    have hp := hA.2.2 s i (ped.sire_lt i s hs)
    simp only [inbreeding, hs, hd, parentEntry] at hi hp
    simp only [parentEntry, hs, hd, mendelianVar]
    rw [symm_entry hA.1 i s, hp, hi, hA.2.1 s]
    ring
  · rename_i s d
    have hi := hA.2.1 i
    have hp := hA.2.2 s i (ped.sire_lt i s hs)
    have hq := hA.2.2 d i (ped.dam_lt i d hd)
    simp only [inbreeding, hs, hd, parentEntry] at hi hp hq
    simp only [parentEntry, hs, hd, mendelianVar]
    rw [symm_entry hA.1 i s, symm_entry hA.1 i d, hp, hq, hi,
      symm_entry hA.1 d s, hA.2.1 s, hA.2.1 d]
    ring

private theorem residual_eq_diagonal {n : ℕ} (ped : Pedigree n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) :
    (1 - ped.parentMatrix) * A * (1 - ped.parentMatrix)ᵀ =
      diagonal (ped.mendelianVar A) := by
  let B := 1 - ped.parentMatrix
  have hc : (B * A * Bᵀ).IsSymm := by
    change (B * A * Bᵀ)ᵀ = B * A * Bᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose, hA.1, Matrix.mul_assoc]
  have lower (i j : Fin n) (hji : j ≤ i) :
      (B * A * Bᵀ) i j = diagonal (ped.mendelianVar A) i j := by
    have hp (p : Option (Fin n)) (hlt : ∀ k, p = some k → k < j) :
        parentEntry (B * A) i p = 0 := by
      cases p with
      | none => rfl
      | some k => exact left_residual_zero ped A hA i k ((hlt k rfl).trans_le hji)
    change (((1 - ped.parentMatrix) * A) *
      (1 - ped.parentMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = _
    rw [right_residual ped ((1 - ped.parentMatrix) * A),
      hp (ped.sire j) (ped.sire_lt j), hp (ped.dam j) (ped.dam_lt j)]
    simp only [zero_add, zero_div, sub_zero]
    by_cases hij : i = j
    · subst j
      rw [residual_diag ped A hA, diagonal_apply_eq]
    · rw [left_residual_zero ped A hA i j (lt_of_le_of_ne hji (Ne.symm hij)),
        diagonal_apply_ne _ hij]
  ext i j
  rcases le_total j i with h | h
  · exact lower i j h
  · rw [symm_entry hc i j]
    by_cases hij : i = j
    · subst j; exact lower i i le_rfl
    · simpa only [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
        using lower j i h

private theorem parent_zero {n : ℕ} (ped : Pedigree n)
    (i j : Fin n) (hij : i ≤ j) : ped.parentMatrix i j = 0 := by
  have hs : ped.sire i ≠ some j := fun h => (not_lt_of_ge hij) (ped.sire_lt i j h)
  have hd : ped.dam i ≠ some j := fun h => (not_lt_of_ge hij) (ped.dam_lt i j h)
  simp [parentMatrix, hs, hd]

private theorem residual_det {n : ℕ} (ped : Pedigree n) :
    (1 - ped.parentMatrix).det = 1 := by
  have ht : (1 - ped.parentMatrix).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [Matrix.sub_apply, parent_zero ped i j hij'.le, hij'.ne]
  rw [det_of_isLowerTriangular _ ht]
  simp [Matrix.sub_apply, parent_zero ped _ _ le_rfl]

/-- **Henderson's `T D Tᵀ` factorization** (Henderson 1976): if `A` is the numerator
relationship matrix of a pedigree with parents before offspring, then every Mendelian sampling
variance `D_i` is positive and `A = (I - P)⁻¹ D ((I - P)⁻¹)ᵀ`.

Source: Henderson (1976). -/
public theorem eq_ldl_of_isTabular (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) :
    (∀ i, 0 < ped.mendelianVar A i) ∧
      A = (1 - ped.parentMatrix)⁻¹ * diagonal (ped.mendelianVar A) *
        ((1 - ped.parentMatrix)⁻¹)ᵀ := by
  refine ⟨variance_pos ped A hA, ?_⟩
  let B := 1 - ped.parentMatrix
  have hB : IsUnit B.det := by
    change IsUnit (1 - ped.parentMatrix).det
    rw [residual_det ped]
    exact isUnit_one
  calc
    A = B⁻¹ * (B * A * Bᵀ) * (B⁻¹)ᵀ := by
      simp only [← Matrix.mul_assoc, nonsing_inv_mul B hB, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul B hB,
        transpose_one, Matrix.mul_one]
    _ = B⁻¹ * diagonal (ped.mendelianVar A) * (B⁻¹)ᵀ := by
      rw [residual_eq_diagonal ped A hA]

end Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl
