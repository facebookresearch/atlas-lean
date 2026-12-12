/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SecondDifferential
import Mathlib.Tactic.NormNum

/-! # A nonzero logarithmic Hessian even for a linear growth rate -/

example : fderiv ℝ (fderiv ℝ Real.log) 2 1 1 = -(1 / 4 : ℝ) := by
  have h := SecondDifferential.log_apply (f := id) (x := (2 : ℝ)) contDiffAt_id (by norm_num) 1 1
  have d : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ :=
    funext fun _ => fderiv_id
  change fderiv ℝ (fderiv ℝ (fun y : ℝ => Real.log (id y))) 2 1 1 = _
  refine h.trans ?_
  rw [d, fderiv_const_apply]
  norm_num
