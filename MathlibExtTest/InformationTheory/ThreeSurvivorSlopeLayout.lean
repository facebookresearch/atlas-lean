/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeSurvivorSlopeLayout
import Mathlib.Tactic

open InformationTheory Finset

-- Seven readings across length twelve. Starting long and ending short prevents floor 13.
example (L R : ℕ → ℝ) (minimum : ∀ i<3,1≤L i ∧ 1≤R i)
    (size : (∑ i∈range 3,(L i+R i))=12) (first : L 0=3) (last : L 2=1) :
    let E := fun x y : ℝ => x^2+x*y+y^2
    ¬((∀ i<3,13≤E (L i) (R i)) ∧ ∀ i,i+1<3 → 13≤E (R i) (L (i+1))) := by
  intro E ok
  have h := (three_survivor_slope_layout 3 (by decide) 4 1 (by norm_num) (by norm_num) L R
    minimum (by norm_num; exact size)).2.mp (by norm_num at *; exact ok)
  have a := h.2 0 (by decide); have b := h.2 1 (by decide)
  change L 0≤L 1 at a; change L 1≤L 2 at b; linarith only [first,last,a,b]
