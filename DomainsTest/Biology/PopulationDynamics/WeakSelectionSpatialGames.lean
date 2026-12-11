/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.WeakSelectionSpatialGames
import Mathlib.Tactic.NormNum

/-! # Tests for the weak-selection reaction -/

@[expose] public section

open SpatialEvolutionaryGame Set

-- A positive off-diagonal shift can turn a balanced bistable game into dominance.
example : reaction (-1) 1 (1 / 2) = 0 ∧ reaction 1 3 (1 / 2) = 1 / 2 := by
  norm_num [reaction]

-- With nonzero equal advantages there is no third root. In the neutral case all states rest.
example (u : ℝ) (hu : u ∈ Ioo 0 1) : reaction 2 2 u ≠ 0 ∧ reaction 0 0 u = 0 := by
  refine ⟨(dominance_regimes hu).2 (by norm_num) (by norm_num) |>.ne', ?_⟩
  simp [reaction]

-- A non-symmetric bistable game has the threshold 1/4, not its complement.
example {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (reaction (-1) 3 u = 0 ↔ u = 1 / 4) ∧ (0 < reaction (-1) 3 u ↔ 1 / 4 < u) := by
  constructor
  · convert interior_root_iff (a := -1) (b := 3) (by norm_num) hu using 2 <;> norm_num
  · convert ((bistable_regime (a := -1) (b := 3) (by norm_num) (by norm_num)).2 u hu).1
      using 2 <;> norm_num

-- Both orientations of imbalance and the standing-front boundary are distinguished.
example : (∫ u in (0 : ℝ)..1, reaction (-1) 3 u) = 1 / 6 ∧
    (∫ u in (0 : ℝ)..1, reaction (-3) 1 u) = -(1 / 6) ∧
    (∫ u in (0 : ℝ)..1, reaction (-2) 2 u) = 0 := by
  norm_num [integral_reaction]
