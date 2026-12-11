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

example (K : ℝ) : ¬ ∀ x y : Tree 4, bhvDistance x y ≤ K * tropicalDistance (by decide) x y := by
  obtain ⟨x, y, _, _, _, ht, hb⟩ := root_swap
  intro h
  have := h x y
  rw [ht, mul_zero] at this
  exact hb.not_ge this
