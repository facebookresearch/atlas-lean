/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.ScreenJacobiFocal

/-! # Tests for the focal-point theorem of a `2 × 2` matrix Jacobi equation -/

open Set Matrix

-- The hypotheses are satisfiable: the flat solution `J t = (1 - t) • 1` with `R = 0` and
-- `θ₀ = -2` meets them on `[0, 1]`, and the theorem yields a zero of `det J` in `(0, 1]`.
private example (I : Matrix (Fin 2) (Fin 2) ℝ) (hI : I = 1) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ((1 - t) • I).det = 0 := by
  have h := ScreenJacobi.exists_det_eq_zero (J := fun r : ℝ ↦ (1 - r) • I) (J' := fun _ ↦ -I)
    (R := fun _ ↦ 0) (a := 0) (θ₀ := -2) (by simp [hI]) (by norm_num)
    (fun t _ i j ↦ by simpa using ((hasDerivAt_id t).const_sub 1).mul_const (I i j))
    (fun t _ i j ↦ by simpa using hasDerivAt_const t ((-I) i j))
    (by simp) (by simp) (by simp)
  subst hI
  rwa [show (0 : ℝ) + 2 / |(-2 : ℝ)| = 1 by norm_num] at h

-- The bound `2 / |θ₀|` is sharp: for the flat solution, `det J` does not vanish on `[0, 1)`.
private example (I : Matrix (Fin 2) (Fin 2) ℝ) (hI : I = 1) :
    ∀ t ∈ Ico (0 : ℝ) 1, ((1 - t) • I).det ≠ 0 := by
  subst hI
  intro t ht
  rw [show ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (1 - t) ^ 2 by simp]
  exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt ht.2))
