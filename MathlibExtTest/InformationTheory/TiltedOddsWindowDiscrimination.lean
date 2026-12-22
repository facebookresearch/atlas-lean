/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TiltedOddsWindowDiscrimination
import Mathlib.Tactic

open InformationTheory Real

-- For multiplier two and half-width multiplier two, center two cannot be
-- optimal: its reduced position 5/2 does not solve the design cubic.
example : let P := fun u : ℝ => u/(1+u)
    let I := fun v : ℝ => P (2*v)-P (v/2)
    let G := fun z : ℝ => (I (2*z)-I (z/2))^2
    ¬∀ z>0,G z≤G 2 := by
  intro P I G best
  obtain ⟨d,_,root,law⟩ := tilted_odds_window_discrimination 2 2 (by norm_num) (by norm_num)
  have e := (law 2 (by norm_num)).mp best
  rw [←e] at root; norm_num at root
