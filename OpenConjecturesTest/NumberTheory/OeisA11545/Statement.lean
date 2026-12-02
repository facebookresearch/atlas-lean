/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import OpenConjectures.NumberTheory.OeisA11545.Statement

open OpenConjectures.NumberTheory.OeisA11545


example : a 0 = 3 := by
  have h : Int.floor Real.pi = 3 := (Int.floor_eq_iff).mpr ⟨by exact_mod_cast (Real.pi_gt_three).le, by exact_mod_cast Real.pi_lt_four⟩
  simp [a, h]
example (h : piPrefixesNonsquare) : ¬ IsSquare (a 1) := h 1
