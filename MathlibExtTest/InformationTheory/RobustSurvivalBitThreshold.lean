/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RobustSurvivalBitThreshold
import Mathlib.Tactic

open Real InformationTheory

-- For possible scales 1 through 9, worst-case information reaches 3/16 only
-- at threshold 3, which is not the arithmetic midpoint.
example (t : ℝ) (ht : 0 < t) :
    min (t / (1+t)^2) (9*t / (9+t)^2) = 3/16 ↔ t = 3 := by
  have h := (robust_survival_bit_threshold 1 9 (by norm_num) (by norm_num)).2.2.2 t ht
  norm_num [Real.sqrt_eq_iff_eq_sq] at h ⊢
  exact h
