/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.CyclicalPedigreeConfiguration
import Domains.Biology.PopulationGenetics.CyclicalPedigreeStationary
import Domains.Biology.PopulationGenetics.CyclicalPedigreeSurvival

open MeasureTheory Matrix
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

-- Both slots at either vertex point to vertex `0`.
private def bothToZero : Pedigree 2 := fun _ => 0

example : bothToZero.multiplicity 1 0 = 2 := by decide

example : bothToZero.inDegree 0 = 4 := by decide

example : bothToZero.transition 1 0 = 1 := by
  change (bothToZero.multiplicity 1 0 : ℝ) / 2 = 1
  rw [show bothToZero.multiplicity 1 0 = 2 by decide]
  norm_num

example : bothToZero.reachesWithin 1 0 1 := by
  let : Quiver (Fin 2) := bothToZero.quiver
  exact ⟨Quiver.Path.cons Quiver.Path.nil ⟨0, rfl⟩, le_rfl⟩

example : (0 : Fin 2) ∉ bothToZero.reachableOutside {0} 1 := fun h => h.2.1 (by simp)

example : (1 : Fin 2) ∈ bothToZero.reachableOutside {0} 1 :=
  ⟨by decide, by decide, .refl⟩

example : bothToZero.IsClosed {0} := by
  rintro v w _ ⟨i, rfl⟩
  rfl

example : law 2 {bothToZero} = (1 / 16 : ℝ≥0∞) := by
  simp [law, Measure.pi_singleton, Fintype.card_prod, ← ENNReal.inv_pow]
  norm_num

example : configurationLaw 2 {bothToZero} = (1 / 16 : ℝ≥0∞) := by
  rw [configurationLaw_eq]
  simp [law, Measure.pi_singleton, Fintype.card_prod, ← ENNReal.inv_pow]
  norm_num

private theorem singleton_eq_component : ({0} : Set (Fin 2)) = bothToZero.component 0 := by
  ext v
  constructor
  · intro hv
    have hv' : v = 0 := by simpa using hv
    subst v
    exact bothToZero.mem_component_self _
  · intro hv
    exact (show bothToZero.IsClosed {0} by rintro i j _ ⟨_, rfl⟩; rfl).mem_of_reachable
      (by simp) hv.1

example : ∃ π : Fin 2 → ℝ, bothToZero.IsStationary π ∧ π 1 = 0 ∧
    ∀ ρ, bothToZero.IsStationary ρ → ρ = π := by
  have hc : bothToZero.IsComponent {0} := ⟨0, singleton_eq_component⟩
  obtain ⟨π, hπ, hout, hu⟩ := bothToZero.stationary_of_closed_component hc
    (by rintro i j _ ⟨_, rfl⟩; rfl)
    (fun i _ => ⟨0, by simp, .single ⟨0, rfl⟩⟩)
  exact ⟨π, hπ, hout 1 (by decide), hu⟩

example : 0 < survivalProbability := lt_trans (by norm_num) survivalProbability_mem.1

end Domains.Biology.PopulationGenetics.CyclicalPedigree
