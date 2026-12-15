/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.ScreenJacobiRaychaudhuri

/-! # Tests for the Raychaudhuri inequality of a `2 × 2` matrix Jacobi equation -/

open Set Matrix

-- For the shear-free flat solution `J t = (1 - t) • 1`, with `R = 0`, the hypotheses of
-- `raychaudhuri_le` hold at `t = 0`, where `θ = -2`, and the inequality is an equality:
-- `θ' = -θ² / 2 = -2`.
private example (I : Matrix (Fin 2) (Fin 2) ℝ) (hI : I = 1) :
    HasDerivAt (fun r : ℝ ↦ (-I * ((1 - r) • I)⁻¹).trace) (-2) 0 ∧
      (-I * ((1 - 0 : ℝ) • I)⁻¹).trace = -2 := by
  have h := ScreenJacobi.raychaudhuri_le (J := fun r : ℝ ↦ (1 - r) • I) (J' := fun _ ↦ -I)
    (R := fun _ ↦ 0) (t := 0)
    (fun i j ↦ by simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (I i j))
    (fun i j ↦ by simpa using hasDerivAt_const (0 : ℝ) ((-I) i j))
    (by simp [hI]) (by simp) (by simp)
  subst hI
  refine ⟨?_, by simp⟩
  convert h.1 using 1
  simp

-- Without symmetry the trace bound fails: `trace A = -2` but `trace (A * A) = 0`.
private example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A = !![-1, -1; 1, -1]) :
    ¬ (A.trace ^ 2 / 2 ≤ (A * A).trace) := by
  subst hA
  simp [trace_fin_two]
  norm_num

-- The Wronskian hypothesis cannot be dropped: for the twisting flat solution `J t = 1 + t • A`,
-- whose Wronskian at `0` is nonzero, the expansion at `t = 0` is `θ = -2` but its derivative is
-- `0 > -θ² / 2 = -2`.
private example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A = !![-1, -1; 1, -1]) :
    HasDerivAt (fun r : ℝ ↦ (A * (1 + r • A)⁻¹).trace) 0 0 ∧
      (A * (1 + (0 : ℝ) • A)⁻¹).trace = -2 ∧
      Aᵀ * (1 + (0 : ℝ) • A) - (1 + (0 : ℝ) • A)ᵀ * A ≠ 0 := by
  have h := ScreenJacobi.hasDerivAt_expansion (J := fun r : ℝ ↦ 1 + r • A) (J' := fun _ ↦ A)
    (R := fun _ ↦ 0) (t := 0)
    (fun i j ↦ by
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (A i j)).const_add ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
    (fun i j ↦ by simpa using hasDerivAt_const (0 : ℝ) (A i j)) (by simp)
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · convert h using 1
    simp [trace_fin_two]
  · simp [trace_fin_two]
    norm_num
  · intro h0
    have := congrFun (congrFun h0 0) 1
    simp at this
