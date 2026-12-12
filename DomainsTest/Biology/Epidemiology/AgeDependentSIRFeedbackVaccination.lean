/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination

/-!
# Tests for the age-dependent SIR model with state-feedback vaccination

Non-vacuity witnesses for the two solution notions and for a term of a Dirac sequence, the
cancellation of the last term of the vaccination law by the tuning functions, and the
nonnegativity of the tuned law at a unit state.
-/

namespace DomainsTest.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination

open MeasureTheory Set
open Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination
open Domains.Biology.Epidemiology.McKendrickVonFoerster (charIntegral)

/-- A model with maximum age `1`, no births and zero rates. -/
def nullModel : Model := ⟨1, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- A model with maximum age `1`, unit birth inflow and unit mortality, recovery and
transmission. -/
def unitModel : Model := ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1⟩

-- The total infected population of the unit density on `[0, 1]` is `1`.
theorem unitModel_totalInfected (t : ℝ) : unitModel.totalInfected (fun _ _ => 1) t = 1 := by
  simp [Model.totalInfected, unitModel]

/-! ### Non-vacuity witnesses -/

/-- The zero state solves the model with zero rates, no births and no vaccination. -/
example : nullModel.IsSolution 1 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact
      { initial := fun _ _ => rfl
        boundary := fun _ _ _ => rfl
        integrable := fun _ _ _ _ _ => by simp [nullModel]
        characteristic := fun _ _ _ _ _ _ _ _ => by simp [charIntegral, nullModel] }

/-- The zero state solves the approximated closed-loop system of the model with zero rates. -/
example : nullModel.IsApproxClosedLoopSolution (fun _ => 0) (fun _ => 0) (fun _ => 1) 1
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, ?_, fun _ _ => ⟨intervalIntegrable_const, intervalIntegrable_const⟩⟩ <;>
    exact
      { initial := fun _ _ => rfl
        boundary := fun _ _ _ => rfl
        integrable := fun _ _ _ _ _ => by simp [nullModel]
        characteristic := fun _ _ _ _ _ _ _ _ => by simp [charIntegral, nullModel] }

/-- The unit density on `[0, 1]` is a term of a Dirac sequence there. -/
example : nullModel.IsDiracSequenceTerm (fun _ => 1) :=
  ⟨fun _ _ => zero_le_one, intervalIntegrable_const, by simp [nullModel]⟩

/-! ### The tuned vaccination law -/

-- With the tuning functions of the source, the last term of the vaccination law vanishes.
example (ν Γ N a : ℝ) :
    unitModel.tunedGain₁ ν Γ N a + (unitModel.mortality a + unitModel.recovery a) *
      (unitModel.mortality a + unitModel.recovery a - unitModel.tunedGain₂ ν Γ N a) = 0 :=
  unitModel.tunedGain₁_add_eq_zero ν Γ N a

/-- The hypotheses of `Model.vaccinationLaw_nonneg` are satisfiable: at the unit state of the
unit model, with `ν = Γ = N = 1`, the tuned vaccination law is nonnegative. -/
example : 0 ≤ unitModel.vaccinationLaw (unitModel.tunedGain₁ 1 1 1) (unitModel.tunedGain₂ 1 1 1)
    (fun _ _ => 1) (fun _ _ => 1) 0 0 := by
  refine unitModel.vaccinationLaw_nonneg ⟨le_rfl, zero_le_one⟩ (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (unitModel_totalInfected 0).le ?_ ?_ ?_
  · rw [unitModel_totalInfected]; exact zero_lt_one
  · exact intervalIntegrable_const
  · simp [unitModel]

end DomainsTest.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination
