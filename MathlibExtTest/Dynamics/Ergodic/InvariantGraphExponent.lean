/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.InvariantGraphExponent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Set SkewProduct

/-- On the unit interval the logistic fibre `2x - x²` has endpoint derivatives `2` and `0`;
 replacing it by `(3x - x²)/2` keeps both multipliers positive, so both exponents are finite. -/
private noncomputable def fibre (x : ℝ) := (3 * x - x ^ 2) / 2

private theorem fibre_deriv (x : ℝ) : deriv fibre x = (3 - 2 * x) / 2 := by
  unfold fibre
  have hd := (((hasDerivAt_id x).const_mul 3).sub ((hasDerivAt_id x).pow 2)).div_const 2
  convert hd.deriv using 1 <;> simp <;> ring

example : graphExponent (Measure.dirac ()) (fun _ ↦ fibre) (fun _ ↦ 1) = Real.log (1 / 2) := by
  rw [graphExponent, integral_dirac, fibre_deriv]
  congr 1
  norm_num

example : graphExponent (Measure.dirac ()) (fun _ ↦ fibre) (fun _ ↦ 0) = Real.log (3 / 2) := by
  simp [graphExponent, fibre_deriv]
