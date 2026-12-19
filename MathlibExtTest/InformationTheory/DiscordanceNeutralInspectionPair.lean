/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscordanceNeutralInspectionPair
import Mathlib.Tactic

open InformationTheory Set

-- At spacing 1/2, with first error 1/8 and second error 1/4, discarding
-- the discordance orientation is not lossless at any start from 1/4 up to 1/2.
example (x : ℝ) (lo : 1/4≤x) (hi : x<1/2) :
    let M := fun a b c : ℝ =>
      (x*a*x+(1/2)*b*(2*x+1/2)+(1-1/2-x)*c*(1+x+1/2))/(x*a+(1/2)*b+(1-1/2-x)*c)
    M ((1/8)*(1-1/4)) ((1-1/8)*(1-1/4)) ((1-1/8)*(1/4)) ≠
      M ((1-1/8)*(1/4)) ((1/8)*(1/4)) ((1/8)*(1-1/4)) := by
  intro M e
  obtain ⟨z,zi,_,all⟩ := discordance_neutral_inspection_pair (1/2) (1/8) (1/4)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := (all x ⟨by linarith,by linarith⟩).mp e; linarith only [zi.2,h,lo]
