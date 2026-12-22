/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomArcOverlapSizes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The layer-cake tails for the overlap are 1 below the forced overlap h and
-- x+y−2t on the sloping segment h<t<x. Integrate the two polynomial pieces.
example (x y : ℝ) :
    let h := max 0 (x+y-1); let F := fun t : ℝ => (x+y)*t^2-4*t^3/3
    h^2+F x-F h=x^2*y-x^3/3+h^3/3 := by
  intro h F; by_cases e : 0≤x+y-1
  · dsimp only [h,F]; rw [max_eq_right e]; ring
  · dsimp only [h,F]; rw [max_eq_left (le_of_not_ge e)]; ring

example :
    let S := fun (x y : ℚ) => x^2*y-x^3/3+(max 0 (x+y-1))^3/3
    (1/2:ℚ)*(2/3)=(5/9)*(3/5) ∧ S (1/2) (2/3)<S (5/9) (3/5) := by
  intro S; norm_num [S]
