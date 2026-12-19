/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ImplicitAngularPhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact checks of the implicit angular phase for an affine pole branch -/

open Filter Topology MathlibExt.AnalyticCombinatorics MathlibExt.SeveralComplexVariables

private abbrev Coordinates := Fin 1 → ℂ

private noncomputable def q : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X (Fin.last 1) - MvPolynomial.X (Fin.castSucc (0 : Fin 1)) - MvPolynomial.C 1

private noncomputable def w : Coordinates := fun _ ↦ 2

private noncomputable def branch (z : Coordinates) : ℂ := z 0 + 1

private theorem smoothBranch : IsSmoothLastBranch q w 3 branch where
  base_ne_zero _ := by norm_num [w]
  pivot_ne_zero := by norm_num
  analyticAt := by
    unfold branch
    exact ((ContinuousLinearMap.proj (0 : Fin 1) : Coordinates →L[ℂ] ℂ).analyticAt w).add
      analyticAt_const
  value_eq := by norm_num [branch, w]
  eventually_eval_eq_zero := Filter.Eventually.of_forall fun z ↦ by
    have hlast : Fin.snoc (α := fun _ : Fin 2 ↦ ℂ) z (1 + z 0) 1 = 1 + z 0 :=
      Fin.snoc_last (α := fun _ : Fin 2 ↦ ℂ) (1 + z 0) z
    simp [q, branch, add_comm (z 0), hlast]
  pivot_derivative_ne_zero := by simp [q]

private theorem pivotDirection_ne_zero : (4 : ℝ) ≠ 0 := by norm_num

-- A nonunit pivot, a nonconstant branch and different direction coordinates exercise all terms.
example :
    (implicitAngularPhase smoothBranch (fun _ ↦ 2) 4 pivotDirection_ne_zero : Germ (𝓝 (0 : Coordinates)) ℂ) =
      ((fun θ : Coordinates ↦
        Complex.log ((2 * Complex.exp (Complex.I * θ 0) + 1) / 3) +
          Complex.I * ((1 / 2 : ℝ) : ℂ) * θ 0) : Germ (𝓝 (0 : Coordinates)) ℂ) := by
  rw [coe_implicitAngularPhase]
  congr 1
  funext θ
  simp [branch, w]
  ring

example : holomorphicGerms.evalAtZero
    (implicitAngularPhase smoothBranch (fun _ ↦ 2) 4 pivotDirection_ne_zero) = 0 := by simp
