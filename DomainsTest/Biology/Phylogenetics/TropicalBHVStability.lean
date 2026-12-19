/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TropicalBHVStability
import Mathlib.Tactic.Linarith

/-! # Boundary checks for tropical stability on quartet tree space -/

open Phylogenetics.Tropical

example : ¬ ∀ x y : Tree 4, CentralRoot x → CentralRoot y →
    tropicalDistance (by decide) x y ≤ bhvDistance x y := by
  obtain ⟨x, y, hx, hy, _, _, _, _, _, ht, hb⟩ := central_quartet_attains
  intro h
  linarith [h x y hx hy]

example : ∃ x y : Tree 4, tropicalDistance (by decide) x y = 5 ∧ bhvDistance x y = √5 := by
  simpa only [Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num] using
    stability_attains (n := 4) (by decide)

-- Recover the entire difference vector using only the public witness specification.
example : ∃ x y : Tree 4,
    (x.length {0, 1}, x.length {2, 3}) = (2, 1) ∧
    (y.length {0, 1}, y.length {2, 3}) = (1, 2) ∧
    (∀ C, x.length C - y.length C =
      if C = {0, 1} then 1 else if C = {2, 3} then -1 else 0) := by
  obtain ⟨x, y, _, _, hxA, hxB, hyA, hyB, hrest, _⟩ := root_swap
  refine ⟨x, y, by rw [hxA, hxB], by rw [hyA, hyB], fun C => ?_⟩
  by_cases hA : C = {0, 1}
  · norm_num [hA, hxA, hyA]
  by_cases hB : C = {2, 3}
  · rw [ite_eq_right hA, ite_eq_left hB, hB, hxB, hyB]
    norm_num
  · simp only [ite_eq_right hA, ite_eq_right hB, hrest C hA hB, sub_self]

example (K : ℝ) : ¬ ∀ x y : Tree 4, bhvDistance x y ≤ K * tropicalDistance (by decide) x y := by
  obtain ⟨x, y, _, _, _, _, _, _, _, _, ht, hb⟩ := root_swap
  intro h
  have := h x y
  rw [ht, mul_zero] at this
  exact hb.not_ge this
