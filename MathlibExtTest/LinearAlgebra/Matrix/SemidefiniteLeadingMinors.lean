/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SemidefiniteLeadingMinors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the semidefinite leading-minor criterion -/

open Matrix
open scoped ComplexOrder

-- The zero determinant is allowed even with nonreal off-diagonal entries.
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 1]
    A.PosSemidef ∧ ¬ A.PosDef := by
  intro A
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, A]
  have hd : A.det = 0 := by norm_num [A, det_fin_two]
  have hps := hA.posSemidef_of_pos_proper_leading_minors (fun k hk hlt ↦ ?_) hd.ge
  · refine ⟨hps, fun hp ↦ hp.det_pos.ne' hd⟩
  · obtain rfl : k = 1 := by omega
    norm_num [leadingPrincipalSubmatrix, det_fin_one, A]

-- In dimension one, nonnegativity of the sole entry suffices, including when it is zero.
example (a : ℂ) (ha : 0 ≤ a) : (diagonal (fun _ : Fin 1 ↦ a)).PosSemidef := by
  let A := diagonal (fun _ : Fin 1 ↦ a)
  have he : a.im = 0 := (Complex.nonneg_iff.mp ha).2.symm
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [A, conjTranspose_apply, Complex.star_def] using Complex.conj_eq_iff_im.mpr he
  apply hA.posSemidef_of_pos_proper_leading_minors (fun k hk hlt ↦ by omega)
  simpa [A, det_fin_one] using ha
