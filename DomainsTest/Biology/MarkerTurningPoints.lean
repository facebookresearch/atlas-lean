/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MarkerTurningPoints
import Mathlib.Tactic.NormNum

/-! # Pure release without clearance -/

open Set Real WantedExt.Biology.MarkerNoBounceRadiationWanted

-- With no baseline production and no clearance, the negative of the burden
-- satisfies the marker equation when the radiation coefficients agree.
example (x : ℝ → ℝ) (hx : 0 < x 0)
    (dx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (-exp (-t) * x t) (Ici 0) t)
    (b a : ℝ) (hb : 0 < b) (hba : b < a) (mn : IsLocalMin (-x) b) :
    ¬ IsLocalMax (-x) a := by
  apply (no_bounce_of_radiation 0 1 1 0 1 0 zero_lt_one zero_lt_one le_rfl zero_le_one
    (by norm_num) x (-x) hx ?_ ?_).2 b a hb hba mn
  · intro t ht
    simpa using dx t ht
  · intro t ht
    simpa using (dx t ht).neg
