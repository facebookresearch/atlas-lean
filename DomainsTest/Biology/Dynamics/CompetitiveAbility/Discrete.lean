/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CompetitiveAbility.EquilibriumStrategies
import Mathlib.Tactic

/-! Tests for `Domains.Biology.Dynamics.CompetitiveAbility.Discrete` and the discrete items of
`Domains.Biology.Dynamics.CompetitiveAbility.equilibriumStrategies_characterization`:

* **the uniform strategy** on the abilities `0, 1/3, 2/3, 1` is a strategy and an equilibrium
  strategy of the two-species game, and a profile of two uniform strategies is an equilibrium
  point;
* **even `M`**: for `M = 2` the point mass at the ability `1/2` is an equilibrium strategy,
  although it is not uniform;
* **odd `M`**: for `M = 1` the strategy with weights `(2, 1)` (mean ability `1/3`) is a strategy
  but no equilibrium strategy;
* **`M = 0`**: the single ability is `0 / 0 = 0`, and the strategy `(1)` of mean ability `0` is an
  equilibrium strategy, so the even case of the characterization needs `M ≠ 0`. -/

namespace DomainsTest.Biology.Dynamics.CompetitiveAbility.Discrete

open Domains.Biology.Dynamics.CompetitiveAbility
open Domains.Biology.Dynamics.CompetitiveAbility.Discrete

/-- The uniform map on four abilities is a strategy. -/
example : IsStrategy (fun _ : Fin (3 + 1) ↦ (1 : ℝ)) := isStrategy_const one_pos

/-- The uniform map on the abilities `0, 1/3, 2/3, 1` is an equilibrium strategy of the game of
two species. -/
example : IsEquilibriumStrategy 3 2 (fun _ ↦ 1) :=
  ((equilibriumStrategies_characterization (n := 2) le_rfl).1 3 ⟨1, rfl⟩ _).mpr
    ⟨1, one_pos, fun _ ↦ rfl⟩

/-- Two uniform strategies of different abundances form an equilibrium point. -/
example : (game 3 2).IsNash ![⟨fun _ ↦ 1, isStrategy_const one_pos⟩,
    ⟨fun _ ↦ 2, isStrategy_const two_pos⟩] := by
  refine ((equilibriumStrategies_characterization (n := 2) le_rfl).2.2.2.1 3).2.1 _ fun k ↦ ?_
  refine ((equilibriumStrategies_characterization (n := 2) le_rfl).1 3 ⟨1, rfl⟩ _).mpr ?_
  fin_cases k
  · exact ⟨1, one_pos, fun _ ↦ rfl⟩
  · exact ⟨2, two_pos, fun _ ↦ rfl⟩

/-- For `M = 2`, the point mass at the ability `x_1 = 1/2` is a strategy of mean ability
`1 / 2`. -/
lemma pointMass_isStrategy : IsStrategy (![0, 1, 0] : Fin (2 + 1) → ℝ) ∧
    mca (![0, 1, 0] : Fin (2 + 1) → ℝ) = 1 / 2 := by
  have hab : abundance (![0, 1, 0] : Fin (2 + 1) → ℝ) = 1 := by
    simp [abundance, Fin.sum_univ_three]
  have hmca : mca (![0, 1, 0] : Fin (2 + 1) → ℝ) = 1 / 2 := by
    simp [mca, hab, ability, Fin.sum_univ_three]
  refine ⟨⟨fun j ↦ ?_, by rw [hab]; norm_num, hmca.le⟩, hmca⟩
  fin_cases j <;> simp

/-- For `M = 2`, the point mass at the ability `1/2` is an equilibrium strategy of the game of
two species, although it is not uniform. -/
example : IsEquilibriumStrategy 2 2 (![0, 1, 0] : Fin (2 + 1) → ℝ) := by
  refine ((equilibriumStrategies_characterization (n := 2) le_rfl).2.1 2 ⟨1, rfl⟩ (by norm_num)
    _).mpr ⟨pointMass_isStrategy.1, pointMass_isStrategy.2, fun j h ↦ ?_, fun j h ↦ ?_⟩
  · have hj : j ≤ 1 := by omega
    interval_cases j <;> rfl
  · obtain rfl : j = 0 := by omega
    rfl

/-- For `M = 1`, the weights `(2, 1)` (mean ability `1/3`) form a strategy. -/
example : IsStrategy (![2, 1] : Fin (1 + 1) → ℝ) := by
  have hab : abundance (![2, 1] : Fin (1 + 1) → ℝ) = 3 := by
    simp [abundance]; norm_num
  refine ⟨fun j ↦ ?_, by rw [hab]; norm_num, ?_⟩
  · fin_cases j <;> norm_num
  · simp [mca, hab, ability]; norm_num

/-- For `M = 1`, the weights `(2, 1)` are no equilibrium strategy of the game of two species. -/
example : ¬ IsEquilibriumStrategy 1 2 (![2, 1] : Fin (1 + 1) → ℝ) := by
  rw [(equilibriumStrategies_characterization (n := 2) le_rfl).1 1 ⟨0, rfl⟩]
  rintro ⟨c, -, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  simp at h0 h1
  linarith

/-- For `M = 0`, the strategy `(1)` has mean ability `0` and is an equilibrium strategy. -/
example : mca (![1] : Fin (0 + 1) → ℝ) = 0 ∧
    IsEquilibriumStrategy 0 2 (![1] : Fin (0 + 1) → ℝ) := by
  have hmca : mca (![1] : Fin (0 + 1) → ℝ) = 0 := by simp [mca, ability]
  refine ⟨hmca, isEquilibriumStrategy_of_eq_zero le_rfl ⟨fun j ↦ ?_, ?_, ?_⟩⟩
  · fin_cases j; norm_num
  · simp [abundance]
  · rw [hmca]; norm_num

end DomainsTest.Biology.Dynamics.CompetitiveAbility.Discrete
