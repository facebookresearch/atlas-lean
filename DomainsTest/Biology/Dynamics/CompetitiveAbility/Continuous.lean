/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CompetitiveAbility.EquilibriumStrategies
import Mathlib.Tactic

/-! Tests for `Domains.Biology.Dynamics.CompetitiveAbility.Continuous` and the continuous items
of `Domains.Biology.Dynamics.CompetitiveAbility.equilibriumStrategies_characterization`:

* **constants**: the constant `1` is a strategy and an equilibrium strategy of the game of two
  species, and the sum of the equilibrium strategies `1` and `2` is one;
* **a non-constant map**: `x ↦ 1 - x` is no equilibrium strategy;
* **abundance and tilt** of a constant map. -/

namespace DomainsTest.Biology.Dynamics.CompetitiveAbility.Continuous

open Domains.Biology.Dynamics.CompetitiveAbility
open Domains.Biology.Dynamics.CompetitiveAbility.Continuous

/-- The constant `1` is a strategy. -/
example : IsStrategy (1 : C(unitInterval, ℝ)) := isStrategy_one

/-- The constant `1` is an equilibrium strategy of the game of two species. -/
example : IsEquilibriumStrategy 2 (1 : C(unitInterval, ℝ)) :=
  ((equilibriumStrategies_characterization (n := 2) le_rfl).2.2.1 _).mpr
    ⟨1, one_pos, fun _ ↦ rfl⟩

/-- The sum of the equilibrium strategies `1` and `2` is an equilibrium strategy. -/
example : IsEquilibriumStrategy 2 (∑ i ∈ ({1, 2} : Finset ℕ),
    ContinuousMap.const unitInterval (i : ℝ)) := by
  refine (equilibriumStrategies_characterization (n := 2) le_rfl).2.2.2.2.1 _ ⟨1, by simp⟩ _
    fun i hi ↦ ((equilibriumStrategies_characterization (n := 2) le_rfl).2.2.1 _).mpr
      ⟨i, ?_, fun _ ↦ rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num

/-- The map `x ↦ 1 - x` on `[0, 1]` is no equilibrium strategy: it is not constant. -/
example : ¬ IsEquilibriumStrategy 2 ⟨fun x : unitInterval ↦ 1 - (x : ℝ), by fun_prop⟩ := by
  rw [(equilibriumStrategies_characterization (n := 2) le_rfl).2.2.1]
  rintro ⟨c, -, hc⟩
  have h0 := hc ⟨0, by simp⟩
  have h1 := hc ⟨1, by simp⟩
  simp at h0 h1
  linarith

/-- A constant map has its value as abundance and zero tilt. -/
example (c : ℝ) : abundance (ContinuousMap.const unitInterval c) = c ∧
    tilt (ContinuousMap.const unitInterval c) = 0 :=
  ⟨abundance_const c, tilt_const c⟩

end DomainsTest.Biology.Dynamics.CompetitiveAbility.Continuous
