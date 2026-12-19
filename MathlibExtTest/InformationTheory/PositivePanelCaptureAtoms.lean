/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PositivePanelCaptureAtoms
import Mathlib.Tactic

open InformationTheory

-- The active rate pairs hidden at size three cannot share the four-trial readings,
-- regardless of their two silent fractions.
example (u U : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) (hU : U ∈ Set.Ico (0:ℝ) 1) :
    let R := fun (w a b z : ℝ) (j : ℕ) => (1-z)*(w*a^j+(1-w)*b^j)/
      ((1-z)*(1-(w*(1-a)^4+(1-w)*(1-b)^4)))
    ∃ j∈Finset.Icc 1 4,R (3/4) (1/4) (3/4) u j≠R (64/91) (1/8) (2/3) U j := by
  dsimp only; by_contra! h
  have e := (positive_panel_capture_atoms (3/4) (1/4) (3/4) u (64/91) (1/8) (2/3) U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu hU).1.mp h
  norm_num at e
