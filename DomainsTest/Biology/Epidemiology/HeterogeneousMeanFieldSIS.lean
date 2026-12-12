/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS

/-!
# Tests for the heterogeneous mean-field SIS model

Witnesses for the definitions of `Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS`:

* for one agent with susceptibility `θ`, the chain on `{susceptible, infected}` infects at rate
  `α` and recovers at rate `1`, and the equilibrium occupancy of the quenched model with `θ = 0`
  is `α / (1 + α)`;
* the infected fraction of a configuration of two agents with one infected agent is `1 / 2`, and
  an infected agent recovers at rate `1` while a susceptible one is infected at rate
  `α + θ / 2`.
-/

open Finset Matrix

namespace DomainsTest.Biology.Epidemiology.HeterogeneousMeanFieldSIS

open Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS

/-- The configuration of `M` agents, all susceptible. -/
abbrev allSusceptible (M : ℕ) : Config M := fun _ => false

/-- The configuration of `M` agents, all infected. -/
abbrev allInfected (M : ℕ) : Config M := fun _ => true

example : infectedFraction (allSusceptible 1) = 0 := by
  simp [infectedFraction, infectedCount]

example : infectedFraction (allInfected 1) = 1 := by
  simp [infectedFraction, infectedCount]

/-- Two agents, the first infected. -/
def firstInfected : Config 2 := fun m => decide (m = 0)

theorem infectedCount_firstInfected : infectedCount firstInfected = 1 := by decide

example : infectedFraction firstInfected = 1 / 2 := by
  simp [infectedFraction, infectedCount_firstInfected]

example (α : ℝ) (θ : Fin 1 → ℝ) : flipRate α θ (allSusceptible 1) 0 = α := by
  simp [flipRate, infectedFraction, infectedCount]

example (α : ℝ) (θ : Fin 1 → ℝ) : flipRate α θ (allInfected 1) 0 = 1 := by
  simp [flipRate]

example (α θ : ℝ) : flipRate α (fun _ : Fin 2 => θ) firstInfected 1 = α + θ / 2 := by
  have h : infectedFraction firstInfected = 1 / 2 := by
    simp [infectedFraction, infectedCount_firstInfected]
  simp [flipRate, firstInfected, h]
  ring

theorem allInfected_eq_update : allInfected 1 = Function.update (allSusceptible 1) 0 true := by
  funext i
  fin_cases i
  simp

theorem allSusceptible_eq_update : allSusceptible 1 = Function.update (allInfected 1) 0 false := by
  funext i
  fin_cases i
  simp

/-- For one agent, the generator infects at rate `α`. -/
example (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allSusceptible 1) (allInfected 1) = α := by
  simp [generator, flipRate, infectedFraction, infectedCount, allSusceptible,
    allInfected_eq_update]

/-- For one agent, the generator recovers at rate `1`. -/
example (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allInfected 1) (allSusceptible 1) = 1 := by
  simp [generator, flipRate, allInfected, allSusceptible_eq_update]

/-- The occupancy of the quenched model with `θ = 0` and one agent is `α / (1 + α)`. -/
example {α : ℝ} (hα : 0 < α) :
    IsQuenchedEquilibrium α (fun _ : Fin 1 => 0) (α / (1 + α)) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · simp

end DomainsTest.Biology.Epidemiology.HeterogeneousMeanFieldSIS
