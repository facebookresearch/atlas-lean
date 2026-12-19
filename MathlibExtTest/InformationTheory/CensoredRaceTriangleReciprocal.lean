/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CensoredRaceTriangleReciprocal
import Mathlib.Tactic

open InformationTheory Set

-- Cutoffs two and three are identical on an entire anchor-six sweep after rescaling.
example : let F := fun c u : ℝ => u*(1+c*u)/(u+c)
    let D := fun c u : ℝ => 1-F c (6*u)/(F c 6*F c u)
    ∃ G>0,∀ u>1,D 2 u=G*D 3 u := by
  intro F D
  have h := (censored_race_triangle_reciprocal 2 3 (by norm_num)).1 6 (by norm_num)
    2 (by norm_num) 4 (by norm_num)
  exact h.2 (h.1.mpr (Or.inr (by norm_num)))
