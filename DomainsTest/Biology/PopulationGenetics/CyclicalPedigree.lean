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

open MeasureTheory ProbabilityTheory Matrix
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

-- A `(3, 1)` incoming degree vector: exactly one target is vertex `1`.
private def soleOne (i : Fin 2 × Fin 2) : Pedigree 2 := fun j => if j = i then 1 else 0

private theorem soleOne_inDegree (i : Fin 2 × Fin 2) :
    (soleOne i).inDegree = fun j => if j = 0 then 3 else 1 := by
  revert i
  decide

private theorem degreeFiber_eq :
    {a : Pedigree 2 | a.inDegree = (soleOne (0, 0)).inDegree} = Set.range soleOne := by
  ext a
  change a.inDegree = (soleOne (0, 0)).inDegree ↔ ∃ i, soleOne i = a
  revert a
  decide

example (i : Fin 2 × Fin 2) : matchingLaw (soleOne (0, 0)) {soleOne i} = (1 / 4 : ℝ≥0∞) := by
  have hi : soleOne i ∈ Set.range soleOne := ⟨i, rfl⟩
  rw [matchingLaw_eq_cond, cond_apply MeasurableSet.of_discrete, degreeFiber_eq,
    Set.inter_singleton_of_mem hi]
  have hpoint (a : Pedigree 2) : law 2 {a} = (1 / 16 : ℝ≥0∞) := by
    simp [law, Measure.pi_singleton, Fintype.card_prod, ← ENNReal.inv_pow]
    norm_num
  have harith : (4 : ℝ≥0∞) * 16⁻¹ = 4⁻¹ := by
    have h := congrArg ENNReal.ofReal (show (4 : ℝ) * 16⁻¹ = 4⁻¹ by norm_num)
    simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 16),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)] using h
  have hinj : Function.Injective soleOne := by decide
  have hmass : law 2 (Set.range soleOne) = (1 / 4 : ℝ≥0∞) := by
    have hs : Set.range soleOne = ↑(Finset.univ.map ⟨soleOne, hinj⟩) := by simp
    rw [hs, ← sum_measure_singleton]
    simp only [hpoint, Finset.sum_const, Finset.card_map, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    simpa using harith
  rw [hpoint, hmass]
  simpa using harith

example (i : Fin 2 × Fin 2) :
    fixedDegreeLaw 2 (fun j => if j = 0 then 3 else 1) = matchingLaw (soleOne i) := by
  rw [matchingLaw_eq_fixedDegreeLaw, soleOne_inDegree]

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
