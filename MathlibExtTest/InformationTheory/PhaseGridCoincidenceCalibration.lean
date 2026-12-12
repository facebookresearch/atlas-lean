/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PhaseGridCoincidenceCalibration
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- A span of three with 60% activity and a span of four with 80% activity
-- are indistinguishable at both resolutions.
example : let F := fun p d w : ℝ => p/d*(∫ u in (0:ℝ)..(min d w),1-u/w)
    F (3/5) 3 1=F (4/5) 4 1 ∧ F (3/5) 3 2=F (4/5) 4 2 := by
  intro F
  apply (phase_grid_coincidence_calibration 3 4 (3/5) (4/5) (by norm_num) (by norm_num)
    (by norm_num)).mpr
  exact Or.inr (by norm_num)
