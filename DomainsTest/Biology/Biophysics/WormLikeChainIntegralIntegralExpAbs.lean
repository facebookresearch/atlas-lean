/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs
import Mathlib.Tactic.NormNum

/-!
# Tests for the worm-like chain double-integral identity

Check the formula at positive persistence length `2` and contour length `3`, and at zero
contour length. The formula is the Kratky–Porod expression (Kratky and Porod (1949);
Tokmakoff, Section 9.2).
-/

namespace DomainsTest.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs

open WantedExt.Biology.Biophysics.WormLikeChainWanted

example :
    ∫ s in (0 : ℝ)..3, ∫ s' in (0 : ℝ)..3, Real.exp (-|s - s'| / 2) =
      12 - 8 * (1 - Real.exp (-3 / 2)) := by
  simpa only [meanSquareEndToEnd, show (2 : ℝ) * 2 * 3 = 12 by norm_num,
    show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] using
    integral_integral_exp_abs 2 3 (by norm_num) (by norm_num)

example :
    ∫ s in (0 : ℝ)..0, ∫ s' in (0 : ℝ)..0, Real.exp (-|s - s'| / 2) = 0 := by
  simpa only [meanSquareEndToEnd, mul_zero, neg_zero, zero_div, Real.exp_zero, sub_self] using
    integral_integral_exp_abs 2 0 (by norm_num) (by norm_num)

end DomainsTest.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs
