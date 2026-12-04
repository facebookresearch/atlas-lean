/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExtremalSecondBidTail

/-! # Checks for the extremal second-bid tail integral -/

open MeasureTheory Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The tail integral scales linearly in the normalization.
example : ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (tailBound (2 / x)) =
    ENNReal.ofReal (2 * (π ^ 2 / 6 - 1)) :=
  lintegral_tailBound (by norm_num)

-- The series value behind the Basel constant.
example : HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2))) (π ^ 2 / 6 - 1) :=
  hasSum_basel_tail

-- Truncating the integral to a bounded window loses at most `(a - 1) + 1/b`.
example : ENNReal.ofReal (π ^ 2 / 6 - 1 - (2 - 1) - 1 / 10) ≤
    ∫⁻ t in Set.Ioo (2 : ℝ) 10, ENNReal.ofReal (tailBound (1 / t)) :=
  basel_middle (by norm_num) (by norm_num)

-- The tail is quadratically small near `u = 0`, and vanishes there.
example : tailBound (1 / 10) ≤ (1 / 10) ^ 2 := tailBound_le_sq (by norm_num)
example : tailBound 0 = 0 := by simp [tailBound]
