/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorStability
import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
import Domains.Biology.Ecology.EvolutionaryFolkTheoremIsNashOfTendsto
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Limits of interior orbits in the Hawk–Dove game

The interior orbit through `(1/4, 3/4)` converges to the ESS `(1/2, 1/2)`, so the folk theorem
gives a Nash equilibrium; the constant orbit at the ESS gives the same conclusion.
-/

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
open MathlibExt.Biology.Dynamics.Replicator
  (isRestPoint_iff_eq_meanFitness_on_support isSolution_const meanFitness_mulVec)

namespace DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremIsNashOfTendsto

private def hawkDove : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 0, 1]

private noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem half_mem : half ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, by norm_num [half, Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [half]

private theorem half_pos : ∀ i, 0 < half i := fun i => by fin_cases i <;> norm_num [half]

private theorem half_isESS : IsESS hawkDove half := by
  refine ⟨half_mem, fun q hq hne => Or.inr ⟨?_, ?_⟩⟩
  · have h1 := hq.2
    simp only [Fin.sum_univ_two] at h1
    simp [hawkDove, half, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith
  · have h1 := hq.2
    simp only [Fin.sum_univ_two] at h1
    have h0 : q 0 - 1 / 2 ≠ 0 := fun h0 => hne <| by
      funext i
      fin_cases i <;> simp [half] <;> linarith
    have hsq := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at hsq
    simp [hawkDove, half, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith

-- Check Nash independently: both pure replies earn exactly the resident payoff.
example : IsNash hawkDove half :=
  isNash_iff_forall_pure_payoff_le.mpr ⟨half_mem, fun i => by
    fin_cases i <;> norm_num [hawkDove, half, mulVec, dotProduct, Fin.sum_univ_two]⟩

-- The interior orbit through `(1/4, 3/4)` converges, so its limit is Nash.
example : IsNash hawkDove half := by
  have h0 : (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∈ simplex (Fin 2) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  obtain ⟨x, hx0, hx⟩ :=
    MathlibExt.Biology.Dynamics.Replicator.exists_isSolution_mulVec hawkDove h0
  have hsol : IsReplicatorSolution hawkDove x := hx.hasDerivAt
  have hstart : x 0 ∈ simplex (Fin 2) := hx0 ▸ h0
  have hstart_pos : ∀ i, 0 < x 0 i := fun i => by
    rw [hx0]
    fin_cases i <;> norm_num
  have hlim : Tendsto x atTop (𝓝 half) :=
    half_isESS.tendsto_of_pos half_pos hsol hstart hstart_pos
  exact isNash_of_tendsto hsol hstart hstart_pos hlim

-- The constant orbit at the ESS converges trivially, giving the same conclusion.
example : IsNash hawkDove half := by
  have hrest : MathlibExt.Biology.Dynamics.Replicator.IsRestPoint
      (fun y => hawkDove *ᵥ y) half := by
    apply isRestPoint_iff_eq_meanFitness_on_support.mpr
    intro i _
    rw [meanFitness_mulVec]
    fin_cases i <;> norm_num [hawkDove, half, mulVec, dotProduct, Fin.sum_univ_two]
  have hsol : IsReplicatorSolution hawkDove (fun _ => half) :=
    isReplicatorSolution_iff_isSolution_mulVec.mpr (isSolution_const hrest)
  have hlim : Tendsto (fun _ : ℝ => half) atTop (𝓝 half) := tendsto_const_nhds
  exact isNash_of_tendsto hsol half_mem half_pos hlim

end DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremIsNashOfTendsto
