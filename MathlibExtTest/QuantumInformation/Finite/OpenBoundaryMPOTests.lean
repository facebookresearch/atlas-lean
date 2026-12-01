/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.OpenBoundaryMPO
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

/-! # Tests for translation-invariant matrix product operators -/

open scoped ComplexOrder Matrix

namespace MathlibExt.QuantumInformation.Finite

private def oneSite : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b ↦ if a = 0 ∧ b = 1 then !![1, 2; 3, 4] else 0

-- The off-diagonal physical slice sends (2, 3) to (8, 18). The left coefficient is i, not -i.
example : openBoundaryMPO 0 ![Complex.I, 1] oneSite ![2, 3] ![0] ![1] = Complex.I * 8 + 18 := by
  rw [openBoundaryMPO_apply_eq_dotProduct]
  norm_num [oneSite, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The right boundary is not conjugated either: the first row gives i + 2 · 3.
example : openBoundaryMPO 0 ![1, 0] oneSite ![Complex.I, 3] ![0] ![1] = Complex.I + 6 := by
  rw [openBoundaryMPO_apply_eq_dotProduct]
  norm_num [oneSite, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def diagonalSlices : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b ↦ if a = b then
    if a = 0 then !![0, 2; 0, 0] else !![0, 0; 3, 0]
  else 0

private theorem diagonalSlices_offdiag (a b : Fin 2) (h : a ≠ b) : diagonalSlices a b = 0 := by
  simp [diagonalSlices, h]

-- The only contributing bond path for 01 is 0 → 1 → 0, giving 1 · 2 · 3 · 5 = 30.
example : openBoundaryMPO 1 ![1, 0] diagonalSlices ![5, 0] ![0, 1] ![0, 1] = 30 := by
  rw [openBoundaryMPO_eq_diagonal _ diagonalSlices _ diagonalSlices_offdiag, Matrix.diagonal_apply_eq]
  norm_num [diagonalSlices, List.ofFn_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

-- The reversed word starts with a slice whose first row is zero.
example : openBoundaryMPO 1 ![1, 0] diagonalSlices ![5, 0] ![1, 0] ![1, 0] = 0 := by
  rw [openBoundaryMPO_apply_eq_dotProduct]
  norm_num [diagonalSlices, List.ofFn_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

-- The second bond slice is M(1, 0) = 0, so the ordered product gives a zero entry.
example : openBoundaryMPO 1 ![1, 0] diagonalSlices ![5, 0] ![0, 1] ![0, 0] = 0 := by
  rw [openBoundaryMPO_apply_eq_dotProduct]
  norm_num [diagonalSlices, List.ofFn_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

-- A client can also use diagonality to get zero at these distinct words.
example : openBoundaryMPO 1 ![1, 0] diagonalSlices ![5, 0] ![0, 1] ![0, 0] = 0 := by
  rw [openBoundaryMPO_eq_diagonal _ diagonalSlices _ diagonalSlices_offdiag, Matrix.diagonal_apply_ne]
  intro h
  have hlast := congrFun h (1 : Fin 2)
  simp at hlast

-- There are no bond paths when the bond dimension is zero.
example (L R : Fin 0 → ℂ) (M : Fin 2 → Fin 2 → Matrix (Fin 0) (Fin 0) ℂ) :
    openBoundaryMPO 0 L M R ![0] ![1] = 0 := by
  rw [openBoundaryMPO_apply_eq_dotProduct]
  simp [dotProduct]

-- A rational input can be cast entrywise and tested directly with Mathlib's matrix positivity.
-- The sole entry is (1/2) · 2 · 1 = 1.
example : (openBoundaryMPO 0 (d := 1) (D := 1)
    (fun _ ↦ ((1 / 2 : ℚ) : ℂ)) (fun _ _ ↦ !![2]) (fun _ ↦ 1)).PosSemidef := by
  classical
  convert (Matrix.PosSemidef.one : (1 : Matrix (Fin 1 → Fin 1) (Fin 1 → Fin 1) ℂ).PosSemidef) using 1
  ext a b
  have hab : a = b := Subsingleton.elim _ _
  rw [openBoundaryMPO_apply_eq_dotProduct]
  norm_num [hab, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_apply]

end MathlibExt.QuantumInformation.Finite
