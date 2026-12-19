/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Particles.StandardModel.OneLoopBetaCoefficient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One-loop QCD beta coefficient checks

The coefficient for six flavors is `7 / (4 π)`, and it is positive for every flavor count up to
sixteen (asymptotic freedom).
-/

public section

open WantedExt.Physics

namespace PhyslibExtTest.Particles.StandardModel.OneLoopBetaCoefficient

-- Six quark flavors give `b₀ = 21 / (12 π) = 7 / (4 π)`.
example : (one_loop_beta_coefficient_three_colors 6).val = 7 / (4 * Real.pi) := by
  rw [(one_loop_beta_coefficient_three_colors 6).property]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

-- Up to sixteen flavors the coefficient is positive.
example (n_f : ℕ) (h : n_f ≤ 16) : 0 < (one_loop_beta_coefficient_three_colors n_f).val := by
  rw [(one_loop_beta_coefficient_three_colors n_f).property]
  have h' : (n_f : ℝ) ≤ 16 := by exact_mod_cast h
  exact div_pos (by linarith) (by positivity)

end PhyslibExtTest.Particles.StandardModel.OneLoopBetaCoefficient
