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
  obtain ⟨x, y, hx, hy, _, _, _, ht, hb⟩ := central_quartet_attains
  intro h
  linarith [h x y hx hy]
