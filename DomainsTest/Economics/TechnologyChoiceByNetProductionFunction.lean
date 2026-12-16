/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.TechnologyChoiceByNetProductionFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for technology choice by a net production function

For the net production function `F(Z, θ) = Zθ - θ²/2` of one factor `Z ≥ 0`, with no other
factor, and one technology `θ`, the selection `θ*(Z) = Z` is an equilibrium selection and the
price of `Z` at technology `θ` is `θ`. An increase in the technology is absolutely biased toward
`Z` at every feasible point and at no infeasible one, and the selection has weak and strong
absolute equilibrium bias at every feasible point. These data meet every hypothesis of
`technologyChoiceByNetProductionFunction`, which gives the same notions. The general form also
takes data that the definition excludes: with negative supplies of `Z` feasible, the increase in
the technology is absolutely biased toward `Z` at `Z = -1`.
-/

set_option autoImplicit false

open WantedExt.Economics.TechnologyChoiceByNetProductionFunctionWanted

namespace DomainsTest.Economics.TechnologyChoiceByNetProductionFunction

-- The net production function `F(Z, θ) = Zθ - θ²/2`, with no other factor and one technology.
noncomputable def netOutput : ℝ → (Fin 0 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  fun Z _ θ => Z * θ 0 - θ 0 ^ 2 / 2

lemma contDiffAt_netOutput (L : Fin 0 → ℝ) (Z : ℝ) (θ : Fin 1 → ℝ) :
    ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) => netOutput p.1 L p.2) (Z, θ) := by
  unfold netOutput
  fun_prop

-- The notions for nonnegative supplies of `Z` and every technology feasible.
noncomputable abbrev economy : TechnologyChoiceData 0 1 :=
  TechnologyChoiceData.ofNetProductionFunction (Set.Ici 0) Set.univ Set.univ netOutput

-- These data meet every hypothesis of the definition, which gives the same notions.
example : (technologyChoiceByNetProductionFunction 0 1 (Set.Ici 0) Set.univ Set.univ
    (fun _ h => h) (fun _ _ i => i.elim0) convex_univ netOutput
    (fun L _ Z _ θ _ => contDiffAt_netOutput L Z θ)).1 = economy :=
  rfl

-- The price of `Z` at technology `θ` is `θ`.
lemma factorPrice_economy : economy.factorPrice = fun _ _ θ => θ 0 := by
  funext Z L θ
  exact (((hasDerivAt_id Z).mul_const (θ 0)).sub_const (θ 0 ^ 2 / 2)).deriv.trans (one_mul _)

-- The equilibrium selection `θ*(Z) = Z`.
def selection : ℝ → (Fin 0 → ℝ) → (Fin 1 → ℝ) := fun Z _ _ => Z

lemma isEquilibriumSelection_selection : economy.IsEquilibriumSelection selection := by
  intro Z hZ L hL
  refine ⟨hZ, hL, Set.mem_univ _, fun η _ => ?_⟩
  change netOutput Z L η ≤ netOutput Z L (selection Z L)
  simp only [netOutput, selection]
  nlinarith [sq_nonneg (η 0 - Z)]

lemma technologyPartial_economy (Z : ℝ) (L : Fin 0 → ℝ) (θ : Fin 1 → ℝ) :
    technologyPartial economy.factorPrice Z L θ 0 = 1 := by
  rw [factorPrice_economy, technologyPartial]
  simp only [Function.update_self]
  exact congrFun deriv_id'' (θ 0)

lemma equilibriumTechnologyEffect_economy (Z : ℝ) (L : Fin 0 → ℝ) :
    equilibriumTechnologyEffect economy.factorPrice selection Z L = 1 := by
  rw [equilibriumTechnologyEffect, Fin.sum_univ_one, technologyPartial_economy]
  simp only [selection, one_mul]
  exact congrFun deriv_id'' Z

-- An increase in the technology is absolutely biased toward `Z` at every feasible point.
example (Z : ℝ) (hZ : 0 ≤ Z) (L : Fin 0 → ℝ) (θ : Fin 1 → ℝ) :
    economy.IsAbsolutelyBiased Z L θ 0 := by
  show Z ∈ Set.Ici 0 ∧ L ∈ Set.univ ∧ θ ∈ Set.univ ∧
    0 ≤ technologyPartial economy.factorPrice Z L θ 0
  rw [technologyPartial_economy]
  exact ⟨hZ, Set.mem_univ _, Set.mem_univ _, zero_le_one⟩

-- No point with a negative supply of `Z` is feasible.
example (L : Fin 0 → ℝ) (θ : Fin 1 → ℝ) : ¬ economy.IsAbsolutelyBiased (-1) L θ 0 := by
  rintro ⟨h, -⟩
  exact absurd (Set.mem_Ici.1 h) (by norm_num)

-- The selection has weak absolute equilibrium bias at every feasible point.
example (Z : ℝ) (hZ : 0 ≤ Z) (L : Fin 0 → ℝ) :
    economy.HasWeakAbsoluteEquilibriumBias selection Z L := by
  show economy.IsEquilibriumSelection selection ∧ Z ∈ Set.Ici 0 ∧ L ∈ Set.univ ∧
    (∀ j : Fin 1, DifferentiableAt ℝ (fun z => selection z L j) Z) ∧
    0 ≤ equilibriumTechnologyEffect economy.factorPrice selection Z L
  rw [equilibriumTechnologyEffect_economy]
  exact ⟨isEquilibriumSelection_selection, hZ, Set.mem_univ _, fun _ => differentiableAt_id,
    zero_le_one⟩

-- The selection has strong absolute equilibrium bias at every feasible point: the price of `Z`
-- along the selection is `Z`, with derivative `0 + 1`.
example (Z : ℝ) (hZ : 0 ≤ Z) (L : Fin 0 → ℝ) :
    economy.HasStrongAbsoluteEquilibriumBias selection Z L := by
  show economy.IsEquilibriumSelection selection ∧ Z ∈ Set.Ici 0 ∧ L ∈ Set.univ ∧
    (∀ j : Fin 1, DifferentiableAt ℝ (fun z => selection z L j) Z) ∧
    HasDerivAt (fun z => economy.factorPrice z L (selection z L))
      (deriv (fun z => economy.factorPrice z L (selection Z L)) Z +
        equilibriumTechnologyEffect economy.factorPrice selection Z L) Z ∧
    0 < deriv (fun z => economy.factorPrice z L (selection Z L)) Z +
      equilibriumTechnologyEffect economy.factorPrice selection Z L
  rw [equilibriumTechnologyEffect_economy]
  refine ⟨isEquilibriumSelection_selection, hZ, Set.mem_univ _, fun _ => differentiableAt_id, ?_⟩
  simp only [factorPrice_economy, selection, deriv_const', zero_add]
  exact ⟨hasDerivAt_id' Z, zero_lt_one⟩

-- The general form takes data that the definition excludes: with negative supplies of `Z`
-- feasible, an increase in the technology is absolutely biased toward `Z` at `Z = -1`.
example (L : Fin 0 → ℝ) (θ : Fin 1 → ℝ) :
    (TechnologyChoiceData.ofNetProductionFunction Set.univ Set.univ Set.univ
      netOutput).IsAbsolutelyBiased (-1) L θ 0 := by
  show (-1 : ℝ) ∈ Set.univ ∧ L ∈ Set.univ ∧ θ ∈ Set.univ ∧
    0 ≤ technologyPartial economy.factorPrice (-1) L θ 0
  rw [technologyPartial_economy]
  exact ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_le_one⟩

end DomainsTest.Economics.TechnologyChoiceByNetProductionFunction
