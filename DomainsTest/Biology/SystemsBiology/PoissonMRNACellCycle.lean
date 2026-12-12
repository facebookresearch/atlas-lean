/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.PoissonMRNACellCycle

open MeasureTheory ProbabilityTheory Real SystemsBiology
open scoped NNReal

private noncomputable def cycle (rate : ℝ≥0) : ReplicatingCellCycle :=
  ⟨rate, 1, by norm_num, 1, 2, by norm_num, by norm_num⟩

-- At replication the second copy has not yet produced any surviving transcript.
example (rate : ℝ≥0) : (cycle rate).mrnaMean 1 =
    rate * (1 - exp (-2) / (2 - exp (-2))) := by
  norm_num [cycle, ReplicatingCellCycle.mrnaMean]

-- The two stages use the transition law of the actual immigration–death chain, not a
-- Poisson ansatz for the starting count. This holds for each deterministic starting count.
example (c : ReplicatingCellCycle) (k t : ℝ≥0) (m n : ℕ) :
    (c.phase k t (Measure.dirac m)).real {n} =
      immigrationDeathLaw k c.degradation m t n := by
  apply thinPoissonImmigration_dirac_real_singleton
  · change exp (-((t : ℝ) * c.degradation)) = _
    rw [mul_comm]
  · rfl

-- One translation at rate 3 per transcript changes P² by 2P+1, not just by 1.
example : (cycle 1).translationGenerator 3 (fun z => (z.2 : ℝ) ^ 2) (2, 4) = 54 := by
  norm_num [cycle, ReplicatingCellCycle.translationGenerator]

-- At zero transcription the unique invariant law gives zero mRNA even after replication.
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (h : (cycle 0).daughterLaw μ = μ) :
    (cycle 0).mrnaLaw (3 / 2) μ = Measure.dirac 0 := by
  have hage : (3 / 2 : ℝ≥0) ∈ Set.Ico 0 (cycle 0).division := by norm_num [cycle]
  have hh := ((ReplicatingCellCycle.equilibrium_mrna (cycle 0)).2 μ h ⟨_, hage⟩).2.1
  simpa [cycle, ReplicatingCellCycle.mrnaMean, poissonMeasure_zero] using hh
