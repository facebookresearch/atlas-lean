/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.ClosedRelationLifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational

private theorem half_step (x : ℝ) : dist x (x / 2) = |x| / 2 := by
  rw [Real.dist_eq, show x - x / 2 = x / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

-- A two-valued relation away from the origin. Halving is a correction, not a direct lift.
example (a : ℝ) : ∃ x : ℝ, 2 * |x| = |(0 : ℝ)| ∧ dist a x ≤ 1 / 2 * dist (2 * a) 0 := by
  let G := {p : ℝ × ℝ | 2 * |p.1| = |p.2|}
  have hc : IsClosed G := isClosed_eq (continuous_fst.abs.const_mul 2) continuous_snd.abs
  have ha : (a, 2 * a) ∈ G := by norm_num [G, abs_mul]
  apply exists_lift_of_residual_descent hc ha 0 (B := 1) (by norm_num) (by norm_num)
  rintro ⟨x, y⟩ hp _ _ hne
  change 2 * |x| = |y| at hp
  change y ≠ 0 at hne
  refine ⟨(x / 2, y / 2), ?_, ?_, ?_, ?_⟩
  · change 2 * |x / 2| = |y / 2|
    norm_num [abs_div]
    linarith
  · change dist (y / 2) 0 < dist y 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact half_lt_self (abs_pos.mpr hne)
  · change dist x (x / 2) ≤ 1 / 2 * (dist y 0 - dist (y / 2) 0)
    rw [half_step]
    norm_num [Real.dist_eq, abs_div]
    linarith
  · change dist y (y / 2) ≤ 1 * (dist y 0 - dist (y / 2) 0)
    rw [half_step]
    norm_num [Real.dist_eq, abs_div]
    linarith

-- The horizontal coefficient 1/2 is necessary at the starting pair (1, 2).
example (A : ℝ) (h : ∃ x : ℝ, 2 * |x| = |(0 : ℝ)| ∧ dist 1 x ≤ A * dist (2 : ℝ) 0) :
    1 / 2 ≤ A := by
  obtain ⟨x, hx, hd⟩ := h
  have hx0 : x = 0 := by simpa using hx
  rw [hx0] at hd
  norm_num [Real.dist_eq] at hd
  linarith

end MathlibExtTest.Analysis.Variational
