/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SignConditionNumberExponentUpper

/-! # Tests for the odd-order obstruction and the decay exponent -/

open Matrix.SignConditionNumber

-- The first obstructed order has minimum condition number at least √2.
example : ENNReal.ofReal (Real.sqrt 2) ≤ minimumConditionNumber ⟨3, by decide⟩ := by
  have h := sqrt_ratio_le_minimumConditionNumber_of_odd (n := 3) (by decide) (by decide)
  norm_num at h
  exact h

-- Order one must not be included in the strict gap: its actual minimum is one.
example : ¬ 1 < minimumConditionNumber ⟨1, by decide⟩ := by
  rw [minimumConditionNumber_one]; exact lt_irrefl _

-- This rules out a particular exponent even without attainment of the supremum.
example : ¬ IsAdmissibleExponent (3 / 2 : ℝ) := by
  intro h
  have hle : ((3 / 2 : ℝ) : EReal) ≤ decayExponent := le_sSup ⟨_, h, rfl⟩
  have hbad : (3 / 2 : ℝ) ≤ 1 := EReal.coe_le_coe_iff.mp (hle.trans decayExponent_le_one)
  norm_num at hbad
