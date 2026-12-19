/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoHorizonSurvivorAliasBand
import Mathlib.Tactic

open InformationTheory Set

-- At a first-horizon discordance of nine twentieths there is a real two-horizon alias.
example : ∃ a b c d : ℝ,a∈Ioo (0:ℝ) 1 ∧ c∈Ioo (0:ℝ) 1 ∧ a*b<c*d ∧
    a+b-2*(a*b)=9/20 ∧ c+d-2*(c*d)=9/20 ∧ a^2+b^2-2*(a*b)^2=c^2+d^2-2*(c*d)^2 := by
  obtain ⟨a,b,c,d,f,g,lt,eq⟩ := (two_horizon_survivor_alias_band (9/20)).mpr (by norm_num)
  exact ⟨a,b,c,d,f.1,g.1,lt,f.2.2,g.2.2,eq⟩
