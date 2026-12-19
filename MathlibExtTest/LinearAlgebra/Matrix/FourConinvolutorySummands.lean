/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FourConinvolutorySummands
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coninvolutory summands need not be unitary or ordinary involutions

The first example displays four summands for an off-diagonal matrix with nonreal conjugate
product spectrum. The second is singular: it has four coninvolutory summands although no
four unitaries can realize its first entry.
-/

namespace Matrix.Coninvolutory.Examples
open scoped ComplexConjugate
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def ci (C : M) := C.map (starRingEnd ℂ) * C = 1
private def A : M := !![0, Complex.I; 1, 0]
private def X : M := !![1, Complex.I; 0, 1]
private def Y : M := !![-1, 0; 0, -1]
private def Z : M := !![-1, 0; 1, 1]
private def W : M := !![1, 0; 0, -1]
private def S : M := !![5, 1 + Complex.I; 0, 0]

example : ci X ∧ ci Y ∧ ci Z ∧ ci W ∧ X + Y + Z + W = A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ci, X, Y, Z, W, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example : A * A.map (starRingEnd ℂ) = !![Complex.I, 0; 0, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]

example : X * X ≠ 1 ∧ Xᴴ * X ≠ 1 := by
  constructor <;> intro h <;> have e := congrArg (fun C : M ↦ C 0 1) h <;>
    norm_num [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e

example : S.det = 0 ∧ ∃ D E F G, ci D ∧ ci E ∧ ci F ∧ ci G ∧ D + E + F + G = S :=
  ⟨by norm_num [S, Matrix.det_fin_two], exists_four_summands S⟩

private lemma bound (U : M) (h : Uᴴ * U = 1) : (U 0 0).re ≤ 1 := by
  have eq := congrArg (fun C : M ↦ (C 0 0).re) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at eq
  nlinarith [sq_nonneg (U 1 0).re, sq_nonneg (U 1 0).im, sq_nonneg (U 0 0).im,
    sq_nonneg ((U 0 0).re - 1)]
private lemma not_four_unitaries : ¬∃ D E F G : M, Dᴴ * D = 1 ∧ Eᴴ * E = 1 ∧
    Fᴴ * F = 1 ∧ Gᴴ * G = 1 ∧ D + E + F + G = S := by
  rintro ⟨D, E, F, G, hd, he, hf, hg, h⟩
  have eq := congrArg (fun C : M ↦ (C 0 0).re) h
  norm_num [S] at eq
  linarith [bound D hd, bound E he, bound F hf, bound G hg]

end Matrix.Coninvolutory.Examples
