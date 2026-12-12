/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AsymmetricPulseDutyDesign
import Mathlib.Tactic

open InformationTheory Real Set

-- Exponents would agree at on-time four in a period of five, with rates one and four.
-- A strictly shorter on-time achieves strictly higher contrast.
example : let U := fun k t : ℝ => exp (-k^2*t)
    let F := fun t : ℝ => (1-U 1 t)*(1-U 2 (5-t))/(1-U 1 t*U 2 (5-t))
    ∃ x∈Ioo (0:ℝ) 4,F 4<F x := by
  intro U F
  obtain ⟨x,xi,_,bound,best⟩ := asymmetric_pulse_duty_design 1 2 5
    (by norm_num) (by norm_num) (by norm_num)
  have b : x<4 := by norm_num at bound; linarith only [bound]
  have h := best 4 (by constructor <;> norm_num)
  exact ⟨x,⟨xi.1,b⟩,lt_of_le_of_ne h.1 (fun e => b.ne' (h.2.mp e))⟩
