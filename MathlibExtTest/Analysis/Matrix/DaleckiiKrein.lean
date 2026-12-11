/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.DaleckiiKrein
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix.Norms.L2Operator

-- The non-analytic C¹ function has derivative 3 at the repeated eigenvalue zero. The
-- imaginary off-diagonal entry inside that eigenspace must be multiplied by 3, whereas
-- the entry from eigenvalue zero to eigenvalue one picks up the secant slope 4.
example :
    let f := fun t : ℝ ↦ 3 * t + ‖t‖ ^ (3 / 2 : ℝ)
    let l : Fin 3 → ℝ := ![0, 0, 1]
    let A : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) :=
      ⟨diagonal (fun i ↦ (l i : ℂ)), isHermitian_diagonal_of_self_adjoint _ (by ext; simp)⟩
    let E : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) :=
      ⟨!![0, Complex.I, 0; -Complex.I, 0, 1; 0, 1, 0], by
        change Matrix.IsHermitian _; ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [conjTranspose_apply]⟩
    ∃ L : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ,
      HasFDerivAt (fun B : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) ↦ cfc f B.val) L A ∧
      (L E) 0 1 = 3 * Complex.I ∧ (L E) 1 2 = 4 := by
  intro f l A E
  have hf : ContDiff ℝ 1 f :=
    (contDiff_const.mul contDiff_id).add (contDiff_norm_rpow (by norm_num))
  have hd : deriv f 0 = 3 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 3).add
      (hasDerivAt_norm_rpow 0 (p := (3 / 2 : ℝ)) (by norm_num))
    change HasDerivAt f _ 0 at h
    simpa only [mul_one, mul_zero, add_zero] using h.deriv
  obtain ⟨L, hL, entries⟩ := hasFDerivAt_cfc_daleckiiKrein f hf A 1 l (by simp [A])
  refine ⟨L, hL, ?_, ?_⟩
  · have h := entries E 0 1
    simpa [l, E, hd] using h
  · have h := entries E 1 2
    norm_num [l, E, dslope_of_ne, slope_def_module, f, Real.zero_rpow, smul_eq_mul] at h
    exact h
