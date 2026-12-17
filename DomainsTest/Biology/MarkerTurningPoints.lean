/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MarkerTurningPoints
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two stationary times and the pure-release limit -/

open Set Real WantedExt.Biology.MarkerNoBounceRadiationWanted

-- Both boundary derivatives vanish, but the descent on the closed interval is strict.
example : StrictAntiOn (fun t : ℝ => t ^ 3 - 6 * t ^ 2 + 9 * t) (Icc 1 3) := by
  apply strictAntiOn_between_stationary _ (fun t => 3 * t ^ 2 - 12 * t + 9)
    (fun _ => 1) (fun _ => 1) (fun t => 6 * t - 12)
  · intro t _
    convert (((hasDerivAt_id' t).pow 3).sub (((hasDerivAt_id' t).pow 2).const_mul 6)).add
      ((hasDerivAt_id' t).const_mul 9) using 1
    ring
  · intro t _
    simp only [one_mul]
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).sub
      ((hasDerivAt_id' t).const_mul 12)).add_const 9 using 1
    ring
  · exact fun _ _ => zero_lt_one
  · exact fun _ _ => zero_lt_one
  · intro a _ b _ h
    linarith
  all_goals norm_num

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
