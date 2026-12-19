/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConfirmationSwitchDuality
import Mathlib.Tactic

open InformationTheory

-- Inverse mean holding times 1/10 and 1/4 admit exactly two interior rate pairs.
example (x y : ℝ) (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (up : x*(1-y)/(1+x)=1/10) (down : y*(1-x)/(1+y)=1/4) :
    (x=1/4 ∧ y=1/2) ∨ (x=1/3 ∧ y=3/5) := by
  have h := ((confirmation_switch_duality (1/4) (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2.2 x y hx hy).1
  norm_num at h
  exact h.mp ⟨up,down⟩
