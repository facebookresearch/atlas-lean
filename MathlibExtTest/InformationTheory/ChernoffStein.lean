/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ChernoffStein

open MeasureTheory InformationTheory.SteinTesting
open scoped ENNReal

-- A false-alarm allowance as small as one percent still gives an infinite exponent for
-- disjoint point masses. Neither likelihood-ratio integrability nor a positive miss is required.
example : exponent (Measure.dirac (0 : ℝ)) (Measure.dirac 1) (1 / 100) = ∞ := by
  apply exponent_top_of_not_ac _ _ _ (by norm_num)
  intro ac
  have h := @ac {0} (by simp [Measure.dirac_apply' _ (measurableSet_singleton _)])
  simp at h
