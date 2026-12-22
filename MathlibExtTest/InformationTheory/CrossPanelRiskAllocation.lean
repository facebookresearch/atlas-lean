/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossPanelRiskAllocation
import Mathlib.Tactic

open Real Set InformationTheory

-- Shared row variance 1, column variance 6 and interaction 6 at budget 6
-- change the square-root ratio to sqrt 2 : sqrt 7, not 1 : sqrt 6.
example (x : ℝ) (hx : x∈Ioo 0 6) :
    1/x+6/(6-x)+6/(x*(6-x))=(sqrt 2+sqrt 7)^2/6 ↔
      x=6*sqrt 2/(sqrt 2+sqrt 7) := by
  have h := ((cross_panel_risk_allocation 1 6 6 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 x hx).2
  norm_num at h ⊢; exact h
