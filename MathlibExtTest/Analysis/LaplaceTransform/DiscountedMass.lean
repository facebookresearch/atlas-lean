/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.DiscountedMass
import MathlibExt.Analysis.LaplaceTransform.SpeedConcavity

open MeasureTheory Real Set EulerLotka

-- Deterministic waiting time and a non-unit mass: the root is log 2.
example : discountedMass (Measure.dirac (1 : ℝ)) (fun _ => 2) id (log 2) = 1 := by
  simp [discountedMass, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  <;> norm_num

-- Waiting time zero is excluded: discounting then leaves the entire mass unchanged.
example (r : ℝ) : discountedMass (Measure.dirac (0 : ℝ)) (fun _ => 2) id r = 2 := by
  simp [discountedMass]
