/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DeNovoRescueProcess

/-! # Tests for Domains.Biology.PopulationGenetics.DeNovoRescueProcess -/

namespace DomainsTest.Biology.PopulationGenetics.DeNovoRescueProcess

open WantedExt.Biology.DeNovoEvolutionaryRescueWanted

open scoped NNReal

/-- The intensity is the mutation supply times the establishment probability. -/
example (Nbar lambda0 mu0 ν pEst t : ℝ) : successfulLineageIntensity Nbar lambda0 mu0 ν pEst t =
    ν * lambda0 * (Nbar * Real.exp (-(mu0 - lambda0) * t)) * pEst := rfl

/-- The rescue probability is the probability of a successful lineage at some integer time. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (C : ℝ≥0 → Ω → ℕ) :
    rescueProbability P C = P.real {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} := rfl

end DomainsTest.Biology.PopulationGenetics.DeNovoRescueProcess
