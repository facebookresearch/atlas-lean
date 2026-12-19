/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalDiscordanceTiltChoice
import Mathlib.Tactic

open InformationTheory

-- Opposite-sided shapes do not cancel: beyond dose two the reciprocal advantage grows.
example (t : ℝ) (ht : 2<t) :
    let F := fun d b : ℝ => 2*d/(1-b+2*d+(1+b)*d^2)
    let ratio := fun d : ℝ => |F d (-1/4)-F d (3/4)| / |F (1/d) (-1/4)-F (1/d) (3/4)|
    ratio t < ratio 2 := by
  intro F ratio
  have h := (reciprocal_discordance_tilt_choice 1 (-1/4) (3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 (by norm_num) (show (2:ℝ)∈Set.Ioi 1 by norm_num)
    (show t∈Set.Ioi (1:ℝ) from lt_trans (by norm_num) ht) ht
  simpa only [one_mul,mul_one] using h
