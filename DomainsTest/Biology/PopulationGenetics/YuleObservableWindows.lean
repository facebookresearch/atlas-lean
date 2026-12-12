/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationGenetics.YuleObservableWindows
import all Domains.Biology.PopulationGenetics.YuleFisherWindows
import all Domains.Biology.PopulationGenetics.YuleSizeCounts
import all Domains.Biology.PopulationGenetics.YuleObservationSets
import all Domains.Biology.PopulationGenetics.YuleHistogram
import all Domains.Biology.PopulationGenetics.YuleMarkedFamilies
import all Domains.Biology.PopulationGenetics.YuleAvoidance
import all Domains.Biology.PopulationGenetics.YuleBirthWindowKernel
import all Domains.Biology.PopulationGenetics.YuleFamilySize
import all Domains.Biology.PopulationGenetics.YuleInitialWindow
import Mathlib.Tactic.Linter.Lint

/-! # Boundary checks for Yule family sizes and observation windows -/

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.YuleImmigration
open scoped NNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ≥0}
  {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}

-- The founding member is alone at the time of immigration, almost surely.
example (h : IsYuleImmigration θ T E P) (hr : 0 < θ) (k : ℕ) :
    P.real {ω | familySize T E k (birthTime T E k 0 ω) ω = 1} = 1 := by
  simpa using h.prob_familySize_succ hr k 0 (s := 0) le_rfl

-- Counting founders at observation time 1 gives the original immigration parameter.
example (h : IsYuleImmigration θ T E P) (hr : 0 < θ) :
    HasLaw (observableCount T E 0 1) (poissonMeasure θ) P := by
  simpa using h.hasLaw_observableCount_zero_left hr 1

-- Adjacent open windows share no time point but their total family counts correlate positively.
example (h : IsYuleImmigration θ T E P) (hr : 0 < θ) :
    0 < cov[fun ω ↦ (observableCount T E 0 1 ω : ℝ),
      fun ω ↦ (observableCount T E 1 2 ω : ℝ); P] :=
  (h.two_windows hr (a := 0) (b := 1) (c := 1) (d := 2)
    le_rfl (by norm_num) le_rfl (by norm_num)).2.2.2.2.2

end

#print axioms WantedExt.Biology.PopulationGenetics.YuleImmigrationWanted.hasLaw_observableCount
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleObservableWindows
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleFisherWindows
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleSizeCounts
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleObservationSets
#print axioms IsYuleImmigration.prob_familySize
#print axioms IsYuleImmigration.prob_familySize_eq_familySize
#print axioms lintegral_prefixWeight
#print axioms IsYuleImmigration.hasLaw_observableCount_zero_left

#print axioms prob_no_descendant_birth
#print axioms IsYuleImmigration.hasLaw_familyMarkCount
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleHistogram
#print axioms IsYuleImmigration.lintegral_marked_arrivals
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleMarkedFamilies
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleAvoidance
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleBirthWindowKernel
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleFamilySize
#lint only unusedArguments in Domains.Biology.PopulationGenetics.YuleInitialWindow
