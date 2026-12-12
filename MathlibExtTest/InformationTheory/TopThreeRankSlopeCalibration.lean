/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TopThreeRankSlopeCalibration
import Mathlib.Tactic

open InformationTheory MeasureTheory Set

-- Rank success rates 5/6 and 11/15 force the extremal pair of opposing slopes.
example (a b : ℝ) (ar : a∈Icc (-1:ℝ) 1) (br : b∈Icc (-1:ℝ) 1) :
    let R := fun (k : ℕ) => ∫ t in (0:ℝ)..1,(t+b*t*(1-t))^k*(1+a*(1-2*t))
    R 1=5/6 → R 2=11/15 → a= -1 ∧ b=1 := by
  intro R one two
  rcases (top_three_rank_slope_calibration (5/6) (11/15) a b).mp ⟨ar,br,one,two⟩ with h|h
  · norm_num at h
  · convert h.2.2.2 using 1 <;> norm_num
