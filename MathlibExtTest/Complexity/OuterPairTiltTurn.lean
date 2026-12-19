/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OuterPairTiltTurn
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let Y := fun t : ℝ => (3*Real.exp (-t)+2*Real.exp (2*t)*Real.exp (2*t))/(1+Real.exp (2*t))
    Y 0=5/2 ∧ ∀ t : ℝ,t≠0 → 5/2<Y t := by
  intro Y
  obtain ⟨z,_,unique,down,up⟩ := outer_pair_tilt_turn 3 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ez := (unique 0).mp (by norm_num); subst z
  have h : Y 0=5/2 := by norm_num [Y]
  refine ⟨h,fun t ne => ?_⟩; rw [←h]; rcases lt_or_gt_of_ne ne with l|l
  · simpa [Y,show (1:ℝ)+1=2 by norm_num] using down (show t∈Set.Iic (0:ℝ) from l.le) (show (0:ℝ)∈Set.Iic 0 from le_rfl) l
  · simpa [Y,show (1:ℝ)+1=2 by norm_num] using up (show (0:ℝ)∈Set.Ici 0 from le_rfl) (show t∈Set.Ici (0:ℝ) from l.le) l
