/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JacobiThreeSpectra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JacobiThreeSpectraTest
open Matrix Matrix.JacobiInverse Polynomial Real
open scoped Polynomial

private abbrev leftIndex (i : Fin 1) : Fin 3 := ⟨i.val, by omega⟩
private abbrev rightIndex (i : Fin 1) : Fin 3 := ⟨2 + i.val, by omega⟩
private noncomputable def three : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 1, 0; 1, 0, 1; 0, 1, 2]

-- The endpoint spectra {-2} and {2} strictly interlace the full spectrum. The labels distinguish
-- this matrix from its reversal, even though their full spectra agree.
example (H : Matrix (Fin 3) (Fin 3) ℝ) (shape : PositiveJacobi H)
    (p : H.charpoly = X ^ 3 - C 6 * X) (hL : H 0 0 = -2) (hR : H 2 2 = 2) : H = three := by
  let f : Fin 3 → ℝ := ![-sqrt 6, 0, sqrt 6]
  let x : Fin 2 → ℝ := ![-2, 2]
  have sq := sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have root : 2 < sqrt 6 := by nlinarith [sqrt_nonneg (6 : ℝ)]
  have fm : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> norm_num [f, Fin.succ])
  have xm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i; norm_num [x, Fin.succ])
  have gap : ∀ i : Fin 2, f i.castSucc < x i ∧ x i < f i.succ := by
    intro i; fin_cases i <;> norm_num [f, x, Fin.succ] <;> exact root
  obtain ⟨_, _, uniq⟩ := existsUnique_of_three_spectra (l := 0) (r := 0) f x finSumFinEquiv fm xm
    gap (fun i j h ↦ by omega) (fun i j h ↦ by omega)
  have product : (∏ i, (X - C (f i))) = X ^ 3 - C 6 * X := by
    simp [f, Fin.prod_univ_succ]; have e := congrArg Polynomial.C sq
    simp only [map_pow] at e; linear_combination -X * e
  have char : three.charpoly = X ^ 3 - C 6 * X := by
    simp [Matrix.charpoly, det_fin_three, three, C_ofNat]; ring
  have hs : PositiveJacobi three := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [three]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [three]
  have left (M : Matrix (Fin 3) (Fin 3) ℝ) :
      (M.submatrix leftIndex leftIndex).charpoly = X - C (M 0 0) := by
    rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq]; rfl
  have right (M : Matrix (Fin 3) (Fin 3) ℝ) :
      (M.submatrix rightIndex rightIndex).charpoly = X - C (M 2 2) := by
    rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq]; rfl
  apply (uniq H ?_).trans (uniq three ?_).symm
  · refine ⟨shape, p.trans product.symm, ?_, ?_⟩
    · rw [left, hL]; simp [x, finSumFinEquiv]
    · rw [right, hR]; simp [x, finSumFinEquiv]
  · refine ⟨hs, char.trans product.symm, ?_, ?_⟩
    · rw [left]; simp [three, x, finSumFinEquiv]
    · rw [right]; simp [three, x, finSumFinEquiv]

-- Unequal arms with a nonsymmetric ordering of the two right-hand diagonal entries:
-- the left block has eigenvalue -3 and the trailing 2×2 block has eigenvalues 0 and 4.
private noncomputable def four : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-3, sqrt 3, 0, 0; sqrt 3, -1, 2, 0; 0, 2, 1, sqrt 3; 0, 0, sqrt 3, 3]

private lemma four_spec : let j : Fin 2 → Fin 4 := fun i ↦ ⟨2 + i.val, by omega⟩
    (four.submatrix j j).charpoly = X * (X - C 4) ∧
      four.charpoly = (X ^ 2 - C 2) * (X ^ 2 - C 18) := by
  intro j
  have e := congrArg (Polynomial.C : ℝ → ℝ[X]) (sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))
  simp only [map_pow, C_ofNat] at e
  constructor
  · simp [Matrix.charpoly, det_fin_two, j, four, submatrix_apply, C_ofNat]
    linear_combination -e
  · rw [Matrix.charpoly, det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, charmatrix_apply, diagonal_apply, four, submatrix_apply,
      show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide, C_ofNat]
    linear_combination (C (sqrt 3) ^ 2 - 3 - 2 * X ^ 2) * e

-- The same full spectrum and the same two labeled blocks force this particular 4×4 matrix.
example (H : Matrix (Fin 4) (Fin 4) ℝ) (shape : PositiveJacobi H)
    (hf : H.charpoly = four.charpoly) (hl : H 0 0 = -3)
    (hr : let j : Fin 2 → Fin 4 := fun i ↦ ⟨2 + i.val, by omega⟩
      (H.submatrix j j).charpoly = X * (X - C 4)) : H = four := by
  let f : Fin 4 → ℝ := ![-3 * sqrt 2, -sqrt 2, sqrt 2, 3 * sqrt 2]
  let x : Fin 3 → ℝ := ![-3, 0, 4]
  have sq := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have lo : 4 < 3 * sqrt 2 := by nlinarith [sqrt_nonneg (2 : ℝ)]
  have hi : sqrt 2 < 3 := by nlinarith
  have fm : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> norm_num [f, Fin.succ])
  have xm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> norm_num [x, Fin.succ])
  have gap : ∀ i : Fin 3, f i.castSucc < x i ∧ x i < f i.succ := by
    intro i; fin_cases i <;> norm_num [f, x, Fin.succ] <;> constructor <;> linarith
  have rm : StrictMono (fun i : Fin 2 ↦ x (finSumFinEquiv (.inr (α := Fin 1) i))) := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro j; fin_cases j; norm_num [x, finSumFinEquiv]
  obtain ⟨_, _, uniq⟩ := existsUnique_of_three_spectra (l := 0) (r := 1) f x finSumFinEquiv fm xm
    gap (fun i j h ↦ by omega) rm
  have e := congrArg (Polynomial.C : ℝ → ℝ[X]) sq
  simp only [map_pow, C_ofNat] at e
  have roots : (∏ i, (X - C (f i))) = (X ^ 2 - C 2) * (X ^ 2 - C 18) := by
    simp [f, Fin.prod_univ_succ, C_ofNat]
    linear_combination (9 * C (sqrt 2) ^ 2 + 18 - 10 * X ^ 2) * e
  have hs : PositiveJacobi four := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [four]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [four]
  have left (M : Matrix (Fin 4) (Fin 4) ℝ) :
      (M.submatrix (fun i : Fin 1 ↦ ⟨i.val, by omega⟩)
        (fun i : Fin 1 ↦ ⟨i.val, by omega⟩)).charpoly =
        X - C (M 0 0) := by rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq]; rfl
  have law := four_spec
  apply (uniq H ?_).trans (uniq four ?_).symm
  · refine ⟨shape, hf.trans (law.2.trans roots.symm), ?_, ?_⟩
    · rw [left, hl]; simp [x, finSumFinEquiv]
    · rw [hr]; simp [Fin.prod_univ_succ, x, finSumFinEquiv]
  · refine ⟨hs, law.2.trans roots.symm, ?_, ?_⟩
    · rw [left]; simp [four, x, finSumFinEquiv]
    · rw [law.1]; simp [Fin.prod_univ_succ, x, finSumFinEquiv]

end JacobiThreeSpectraTest
