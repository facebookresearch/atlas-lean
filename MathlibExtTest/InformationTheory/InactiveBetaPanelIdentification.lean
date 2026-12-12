/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InactiveBetaPanelIdentification
import Mathlib.Tactic

open InformationTheory

-- The first three rates 1/4, 1/6, 1/8 force both shapes to be one,
-- half the items to be active, and a fourth all-success rate of 1/10.
example (a b f : ℝ) (ap : 0<a) (bp : 0<b) (fp : 0<f) (fu : f≤1)
    (one : 1/4=f*a/(a+b)) (two : 1/6=(1/4)*(a+1)/(a+b+1))
    (three : 1/8=(1/6)*(a+2)/(a+b+2)) : a=1 ∧ b=1 ∧ f=1/2 ∧ (1/8)*(a+3)/(a+b+3)=1/10 := by
  have h := (inactive_beta_panel_identification (1/4) (1/6) (1/8) (by norm_num)
    (by norm_num)).2.2 a b f ⟨ap,bp,fp,fu,one,two,three⟩
  norm_num at h
  exact h
