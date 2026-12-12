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

private def cycle (λ₁ : ℝ≥0) : ReplicatingCellCycle :=
  ⟨λ₁, 1, by norm_num, 1, 2, by norm_num, by norm_num⟩

-- At replication the second copy has not yet produced any surviving transcript.
example (λ₁ : ℝ≥0) : (cycle λ₁).mrnaMean 1 =
    λ₁ * (1 - exp (-2) / (2 - exp (-2))) := by
  norm_num [cycle, ReplicatingCellCycle.mrnaMean]

-- At zero transcription the unique invariant law gives zero mRNA even after replication.
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (h : (cycle 0).daughterLaw μ = μ) :
    (cycle 0).mrnaLaw (3/2) μ = Measure.dirac 0 := by
  have hage : (3/2 : ℝ≥0) ∈ Set.Ico 0 (cycle 0).division := by norm_num [cycle]
  have hh := ((ReplicatingCellCycle.equilibrium_mrna (cycle 0)).2 μ h ⟨_, hage⟩).2.1
  simpa [cycle, ReplicatingCellCycle.mrnaMean, poissonMeasure_zero] using hh
