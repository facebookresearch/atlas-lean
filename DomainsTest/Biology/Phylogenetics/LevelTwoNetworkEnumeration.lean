/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LevelTwoNetworkConstants
import Domains.Biology.Phylogenetics.LevelTwoNetworkClasses
import Mathlib.Tactic.NormNum

/-! # Boundary and coefficient checks for level-two generator specifications -/

@[expose] public section

open Phylogenetics.LevelTwo PowerSeries

-- One more size than the eight five-term prefixes, using the labelled normalization.
example : labelledCoeff false .treeChild 5 = 5732775 := by decide +kernel

-- At size four even the two galled tree-child planarity regimes are distinguishable.
example : labelledCoeff true .galledTreeChild 3 < labelledCoeff false .galledTreeChild 3 := by
  decide +kernel

example (outer : Bool) (f : Family) : constantCoeff (egf outer f) = 0 := by
  exact (lagrangeSolution_spec _ _).1

-- The discrepancy at size five is in the integer list, not the displayed EGF coefficient.
example : coeff 5 (egf false .treeChild) = 3333 / 4 := by
  have h := labelledCoeff_eq false .treeChild 4
  rw [show labelledCoeff false .treeChild 4 = 99990 by decide +kernel] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

-- A labelled singleton with a loop is not an admissible one-leaf network.
private def looped : Presentation 1 := ⟨1, ⟨fun _ _ => True⟩, 0, id⟩

example : ¬ looped.IsLevelTwo := fun h => h.1 looped.root (.single trivial)

-- The outer-planar and unrestricted general growth bases lie on opposite sides of 14.
example :
    1 / (Real.exp 1 * sideCurve true .general (criticalSide true .general)) < 14 ∧
      14 < 1 / (Real.exp 1 * sideCurve false .general (criticalSide false .general)) := by
  have h := (constants_enclosed true .general).2.2
  have k := (constants_enclosed false .general).2.2
  norm_num [tabulation, abs_lt] at h k ⊢
  constructor <;> linarith
