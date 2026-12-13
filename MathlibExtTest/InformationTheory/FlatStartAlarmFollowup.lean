/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatStartAlarmFollowup
import Mathlib.Tactic

open InformationTheory Set

-- Retentions 3/5 and 4/5 can agree through tick four but disagree at tick nineteen.
example : let A:=fun (r g c : ℝ) (n : ℕ) => c+g*(r^n-(1-r)^n)
    ∃ G>0,∃ C : ℝ,A (3/5) 2 1 4=A (4/5) G C 4 ∧ A (3/5) 2 1 19≠A (4/5) G C 19 := by
  intro A; have h:=(flat_start_alarm_followup (3/5) (4/5) (by norm_num)).2 2 (by norm_num) 1
  obtain ⟨G,gp,C,fit⟩:=h.1; have law:=h.2 G gp C fit
  exact ⟨G,gp,C,(law 4 (by decide)).mpr (by decide),fun e => (by decide : ¬19≤4)
    ((law 19 (by decide)).mp e)⟩
