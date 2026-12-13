/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SquaredBoundarySlackAdjacency
import Mathlib.Tactic

-- Each tuple is an actual ring. Swapping the two local minima gives
-- equal unsquared scans at *every* real threshold, but changes the
-- larger neighbors of length one, visible to the squared scans.
example :
    let excess := fun (r x : ℝ) => max 0 (r-x)
    let scan := fun (n : ℕ) (a b c d e f x : ℝ) =>
      let w := fun i j => (excess i x*excess j x)^n
      w a b+w b c+w c d+w d e+w e f+w f a
    (∀ x,scan 1 1 3 4 2 5 6 x=scan 1 2 3 4 1 5 6 x) ∧
      scan 2 1 3 4 2 5 6 (1/2)≠scan 2 2 3 4 1 5 6 (1/2) := by
  intro excess scan; constructor
  · intro x; by_cases h : x≤2
    · dsimp only [scan,excess]; simp only [pow_one]
      rw [max_eq_right (by linarith only [h] : 0≤3-x),max_eq_right (by linarith only [h] : 0≤4-x),
        max_eq_right (by linarith only [h] : 0≤5-x),max_eq_right (by linarith only [h] : 0≤6-x)]
      ring
    · dsimp only [scan,excess]; simp only [pow_one]
      rw [max_eq_left (by linarith only [not_le.mp h] : 1-x≤0),
        max_eq_left (by linarith only [not_le.mp h] : 2-x≤0)]
  · norm_num [scan,excess,max_def]
