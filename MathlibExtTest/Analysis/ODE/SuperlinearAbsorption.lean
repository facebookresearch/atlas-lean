/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.SuperlinearAbsorption
import Mathlib.Tactic.NormNum

/-! # Uniform quadratic absorption at the entry-time endpoint -/

example {x v : ℝ → ℝ} (hx : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hv : ∀ t ≥ 0, 1 ≤ x t → v t ≤ -(x t ^ 2)) : x 1 ≤ 1 := by
  apply Real.le_of_superlinear_dissipation (q := 2) (c := 1) (by norm_num) zero_lt_one
    le_rfl hx
  · simpa using hv
  · norm_num
