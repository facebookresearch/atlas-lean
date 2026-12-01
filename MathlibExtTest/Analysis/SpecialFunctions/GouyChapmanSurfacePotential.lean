/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.GouyChapmanSurfacePotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WantedExt.Biology.Biophysics.GouyChapmanWanted

-- At zero surface potential both sides are one.
example : Real.exp (-(0 : ℝ) / 2) = 1 := by norm_num

example : (1 - Real.tanh (0 / 4)) / (1 + Real.tanh (0 / 4)) = 1 := by norm_num

-- Compute the two sides at `g = exp 2` in terms of `exp 1` and its inverse.
example : (1 - Real.exp 2) / (1 + Real.exp 2) =
    (Real.exp (-1) - Real.exp 1) / (Real.exp 1 + Real.exp (-1)) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.exp_neg]
  field_simp (disch := positivity)
  ring

example : -Real.tanh (Real.log (Real.exp 2) / 2) =
    (Real.exp (-1) - Real.exp 1) / (Real.exp 1 + Real.exp (-1)) := by
  rw [Real.log_exp, show (2 : ℝ) / 2 = 1 by norm_num, Real.tanh_eq]
  ring

example : (1 - Real.exp 2) / (1 + Real.exp 2) = -Real.tanh (Real.log (Real.exp 2) / 2) :=
  surface_potential_identities.2 _ (Real.exp_pos _)

end WantedExt.Biology.Biophysics.GouyChapmanWanted
