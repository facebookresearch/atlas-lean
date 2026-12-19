/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiamondCoordinatePredictionCut
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- A cut at one half has optimal reports 1/6 and 7/18 and risk 5/108.
example : let part := fun t u : ℝ => 2*(∫ w in (0:ℝ)..t,∫ y in (0:ℝ)..w,(y-u)^2)
    part (1/2) (1/6)+part 1 (7/18)-part (1/2) (7/18)=5/108 := by
  intro part
  have h := (diamond_coordinate_prediction_cut.2 (1/2) (by constructor <;> norm_num)
    (1/6) (7/18)).1
  exact h.trans (by norm_num)
