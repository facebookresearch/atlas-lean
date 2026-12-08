/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondMatrixLemmaConstants

open Real
open scoped Nat

-- The comparison at `g = 2`, the tightest case (the two sides are about `3.344` and `3.362`).
example :
    3 / 2 + max 0 (((2 : ℕ) : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * ((2 : ℕ) : ℝ))) -
        1 / 2 * log ((2 : ℕ)! : ℝ)) / max 1 (log ((2 : ℕ)! : ℝ)) ≤
      11 * (π / 6 - ((2 : ℕ) : ℝ) / 2 *
        (log (11 * max 1 (log ((2 : ℕ)! : ℝ))) / (11 * max 1 (log ((2 : ℕ)! : ℝ))))) :=
  GaudronRemond.polarizedMatrixLemma_constant_le 2 (by norm_num)

-- For every `g ≥ 1`, `c₁(g) ≥ 3/22`, since `c₂(g) ≥ 3/2`.
example (g : ℕ) (hg : 1 ≤ g) :
    3 / 22 ≤ π / 6 - (g : ℝ) / 2 *
      (log (11 * max 1 (log (g ! : ℝ))) / (11 * max 1 (log (g ! : ℝ)))) := by
  have h := GaudronRemond.polarizedMatrixLemma_constant_le g hg
  have h0 : 0 ≤ max 0 ((g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * log (g ! : ℝ)) /
      max 1 (log (g ! : ℝ)) :=
    div_nonneg (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))
  linarith
