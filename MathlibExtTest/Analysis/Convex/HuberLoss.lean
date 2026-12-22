/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.HuberLoss
import Mathlib.Tactic.NormNum

/-! # Boundary checks for the squared-normalization Huber loss -/

@[expose] public section

open scoped NNReal

example : Real.huberLoss 2 (-3) = 8 ∧ Real.huberLoss 2 2 = 4 ∧ Real.huberLoss 0 7 = 0 := by
  norm_num [Real.huberLoss]

example : deriv (Real.huberLoss 2) (-2) = -4 ∧ deriv (Real.huberLoss 2) 3 = 4 := by
  rw [(Real.hasDerivAt_huberLoss 2 (-2)).deriv, (Real.hasDerivAt_huberLoss 2 3).deriv]
  norm_num

example : ¬ LipschitzWith 1 (deriv (Real.huberLoss 2)) := by
  intro h
  have := Real.two_le_of_lipschitzWith_deriv_huberLoss (by norm_num : (0 : ℝ≥0) < 2) h
  norm_num at this
