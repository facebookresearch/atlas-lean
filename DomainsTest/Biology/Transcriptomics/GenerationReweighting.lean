/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Transcriptomics.BranchingSDE.Empirical
import Domains.Biology.Transcriptomics.BranchingSDE.Lineage
import Domains.Biology.Transcriptomics.BranchingSDE.Events
import Domains.Biology.Transcriptomics.GenerationReweighting
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.GenerationStructuredBranchingSDEWanted
open WantedExt.Biology.GenerationReweightingWanted
open scoped ENNReal NNReal

namespace DomainsTest.Biology.Transcriptomics.GenerationReweighting

-- Both binary choices survive the address sum even if their spatial positions coincide.
open scoped Classical in
example : (∑' a : Cell, if a.length = 1 then (1 : ℝ≥0∞) else 0) = 2 := by
  simpa only [pow_one] using tsum_cells_length 1

private noncomputable def founderOnly : Genealogy 1 Unit where
  birth a _ := if a = [] then 0 else ⊤
  lifetime _ _ := ⊤
  path _ _ _ := 0
  divides _ _ := false

-- At the initial time the founder has unit weight and an unborn daughter contributes zero.
example : reweightedEmpirical founderOnly 0 () univ = 1 := by
  classical
  rw [reweightedEmpirical, Measure.sum_apply _ MeasurableSet.univ,
    tsum_eq_single ([] : Cell)]
  · simp [Alive, founderOnly]
  · intro a ha
    simp [Alive, founderOnly, ha]

example (M : LineageData 1) (ξ : Driving 1) :
    (M.birth [] ξ, M.start [] ξ) = (0, drivingInitial ξ) := by
  rw [LineageData.birth_nil, LineageData.start_nil]

-- The root is counted with survival weight one at age zero under the exponential clock law.
open scoped Classical in
example (M : LineageData 1) (μ : Measure (Driving 1)) [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun i (ξ : Driving 1) => ξ i) μ)
    (hclock : HasLaw (drivingClock ([] : Cell)) (expMeasure 1) μ) :
    (∫⁻ ξ, if M.alive [] 0 ξ then (1 : ℝ≥0∞) else 0 ∂μ) = 1 := by
  have h := M.lintegral_alive hind [] hclock (f := fun _ => 1) measurable_const 0
  simpa [LineageData.birth_nil, LineageData.hazard, integratedIntensity] using h

end DomainsTest.Biology.Transcriptomics.GenerationReweighting
