/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.RestaurantSelection
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.RestaurantSelection

namespace MathlibExtTest.GameTheory.RestaurantSelection

private noncomputable def board : Finset (ℝ × ℝ) := {(0, 0), (4, 0), (0, 2), (4, 2)}
private noncomputable def topRow : Finset (ℝ × ℝ) := {(0, 2), (4, 2)}
private noncomputable def diagonal : Finset (ℝ × ℝ) := {(0, 0), (4, 2)}

-- A horizontal line keeps the top row with the correct cardinality and touches no point.
example : Legal board topRow := by
  refine ⟨by norm_num [board, topRow, Prod.mk.injEq], 0, -1, -1, Or.inr (by norm_num), ?_, ?_⟩
  · intro p hp; simp only [board, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [board, topRow, filter_insert, filter_singleton]

-- Having half the points is not sufficient: a diagonal of a rectangle cannot be kept.
example : ¬ Legal board diagonal := by
  rintro ⟨_, a, b, c, _, _, eq⟩
  have keep (p : ℝ × ℝ) (h : p ∈ diagonal) : a * p.1 + b * p.2 < c := by
    rw [eq] at h; exact (mem_filter.mp h).2
  have cut (p : ℝ × ℝ) (h : p ∈ board) (hout : p ∉ diagonal) : c ≤ a * p.1 + b * p.2 := by
    apply le_of_not_gt; intro hl; apply hout; rw [eq]; exact mem_filter.mpr ⟨h, hl⟩
  have h₁ := keep (0, 0) (by simp [diagonal]); have h₂ := keep (4, 2) (by simp [diagonal])
  have h₃ := cut (4, 0) (by simp [board]) (by norm_num [diagonal, Prod.mk.injEq])
  have h₄ := cut (0, 2) (by simp [board]) (by norm_num [diagonal, Prod.mk.injEq])
  dsimp only at h₁ h₂ h₃ h₄; linarith

-- The payoff has an interaction term and can be negative; the mean is not an extremum.
private def reward (p : ℝ × ℝ) : ℝ := p.1 * p.2 + p.2 - 3
private theorem size : board.card = 2 ^ 2 := by norm_num [board, Prod.mk.injEq]
example : value reward 2 board size = 0 := by
  rw [value_eq_mean]; norm_num [board, reward, sum_insert, Prod.mk.injEq]

example : value reward 0 {(7, 3)} (by simp) = 21 := by rw [value_eq_mean]; norm_num [reward]

-- Distinct locations may share both their ordinate and their line with all the other points.
example : ∃ T, Legal ({(2, 7), (3, 7), (8, 7), (11, 7), (20, 7), (25, 7)} : Finset (ℝ × ℝ)) T :=
  exists_legal _ 2 (by norm_num [Prod.mk.injEq])

#print axioms MathlibExt.GameTheory.RestaurantSelection.exists_legal
#print axioms MathlibExt.GameTheory.RestaurantSelection.value_eq_mean
#print axioms MathlibExt.GameTheory.RestaurantSelection.optimal_opposite_sides

end MathlibExtTest.GameTheory.RestaurantSelection
