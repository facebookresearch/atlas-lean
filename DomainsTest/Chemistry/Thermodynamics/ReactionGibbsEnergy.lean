/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy
import Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-!
# Checks for the molar reaction Gibbs energy

The examples use the ammonia synthesis `N₂ + 3 H₂ → 2 NH₃`, with stoichiometric numbers
`-1, -3, 2`, so that reactants and products enter with opposite signs. The fourth example takes the
potentials in the activity form of `electrochemicalPotential` at unit activities, and the last
evaluates `WantedExt.Chemistry.molarReaction_gibbsEnergy` on given potentials.
-/

namespace Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy.Tests

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- Stoichiometric numbers of `N₂ + 3 H₂ → 2 NH₃`, in the order `N₂, H₂, NH₃`. -/
private def ammonia : Fin 3 → ℝ := ![-1, -3, 2]

-- `2 * 5 - 1 * 1 - 3 * 2 = 3`, and the affinity is `-3`.
private theorem ammonia_molarReactionGibbsEnergy :
    molarReactionGibbsEnergy ammonia ![1, 2, 5] = 3 ∧
      reactionAffinity ammonia ![1, 2, 5] = -3 := by
  simp [reactionAffinity, molarReactionGibbsEnergy, ammonia, dotProduct, Fin.sum_univ_three]
  norm_num

-- Standard potentials `T`, `2 T` and `0` give `Δr G° = -T - 6 T = -7 T` at every temperature.
private theorem ammonia_standard (T : ℝ) :
    standardMolarReactionGibbsEnergy ammonia ![fun T ↦ T, fun T ↦ 2 * T, fun _ ↦ 0] T =
      -7 * T := by
  simp [standardMolarReactionGibbsEnergy, molarReactionGibbsEnergy, ammonia, dotProduct,
    Fin.sum_univ_three]
  ring

-- Writing the reaction as `½ N₂ + 3/2 H₂ → NH₃` halves both energies.
private theorem ammonia_half (μ : Fin 3 → ℝ) (μ₀ : Fin 3 → ℝ → ℝ) (T : ℝ) :
    molarReactionGibbsEnergy ((1 / 2 : ℝ) • ammonia) μ = molarReactionGibbsEnergy ammonia μ / 2 ∧
      standardMolarReactionGibbsEnergy ((1 / 2 : ℝ) • ammonia) μ₀ T =
        standardMolarReactionGibbsEnergy ammonia μ₀ T / 2 := by
  rw [molarReactionGibbsEnergy_smul, standardMolarReactionGibbsEnergy_smul]
  constructor <;> ring

-- For neutral species at unit activity, `μ i = μ₀ i T`, so `Δr G = Δr G°`.
private theorem unit_activity_neutral (ν : Fin 3 → ℝ) (μ₀ : Fin 3 → ℝ → ℝ) (R T F φ : ℝ) :
    molarReactionGibbsEnergy ν (fun i ↦ electrochemicalPotential (μ₀ i T) R T F 0 φ 1) =
      standardMolarReactionGibbsEnergy ν μ₀ T := by
  simp [standardMolarReactionGibbsEnergy]

-- The construction recovers the given potentials `1, 2, 5` from their activities at `T = 3`.
private theorem molarReaction_gibbsEnergy_ammonia (μ₀ : Fin 3 → ℝ → ℝ) :
    (WantedExt.Chemistry.molarReaction_gibbsEnergy (Fin 3) μ₀ 2 two_pos).1.1 ammonia 3
      (fun i ↦ relativeActivity (![1, 2, 5] i) (μ₀ i 3) 2 3 0 0 0) = 3 := by
  rw [(WantedExt.Chemistry.molarReaction_gibbsEnergy (Fin 3) μ₀ 2 two_pos).2.1 ammonia _ 3
    three_pos, ← ammonia_molarReactionGibbsEnergy.1]
  rfl

end Domains.Chemistry.Thermodynamics.ReactionGibbsEnergy.Tests
