/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgentAdoptionGalerkin

/-!
# Tests for the Galerkin projection of the agent-based adoption model

Witnesses for the definitions of `Domains.Biology.Epidemiology.AgentAdoptionGalerkin` for one agent
on the real line, with one status and the partition `A₀ = (-∞, 0]`, `A₁ = (0, ∞)`, and for count
matrices:

* the ansatz function of the count matrix with one agent in `A₀` is `1` at a position `-1` and `0`
  at the position `1`;
* the count matrices of one agent in one status and two regions are the two unit matrices;
* the matrix `L̂` has the entry `λ^{(01)}` from the state with the agent in `A₀` to the state with
  the agent in `A₁`, and the diagonal entry `-λ^{(01)}`;
* the matrix `Ĝ` of two statuses in one region has the entry `f_{01}^{(0)}` from the state with
  the agent in status `0` to the state with the agent in status `1`.
-/

open MeasureTheory Finset

namespace DomainsTest.Biology.Epidemiology.AgentAdoptionGalerkin

open Domains.Biology.Epidemiology.AgentAdoptionGalerkin

/-- The partition `A₀ = (-∞, 0]`, `A₁ = (0, ∞)` of the real line. -/
def A : Fin 2 → Set ℝ := ![Set.Iic 0, Set.Ioi 0]

example : ansatz (na := 1) (ns := 1) A (unitCount 0 0) (fun _ => -1, fun _ => 0) = 1 := by
  simp [ansatz, unitCount, A]

example : ansatz (na := 1) (ns := 1) A (unitCount 0 0) (fun _ => 1, fun _ => 0) = 0 := by
  simp [ansatz, unitCount, A]

example : states 1 2 1 = {unitCount 0 0, unitCount 0 1} := by decide +revert

example : unitCount (ns := 1) (m := 2) 0 0 ∈ states 1 2 1 := by decide

/-- The migration matrix: from the agent in `A₀` to the agent in `A₁` the entry is `λ^{(01)}`. -/
example (lam : Fin 1 → Fin 2 → Fin 2 → ℝ) :
    migrationMatrix lam (unitCount 0 0) (unitCount 0 1) = lam 0 0 1 := by
  have e1 : unitCount (ns := 1) (m := 2) 0 1 + unitCount 0 0 = unitCount 0 0 + unitCount 0 1 := by
    decide
  have e2 : unitCount (ns := 1) (m := 2) 0 1 ≠ unitCount 0 0 := by decide
  simp [migrationMatrix, Fin.sum_univ_two, e1, e2, unitCount]

example (lam : Fin 1 → Fin 2 → Fin 2 → ℝ) :
    migrationMatrix lam (unitCount 0 0) (unitCount 0 0) = -lam 0 0 1 := by
  have e : unitCount (ns := 1) (m := 2) 0 0 ≠ unitCount 0 1 := by decide
  simp [migrationMatrix, Fin.sum_univ_two, e, unitCount]

/-- The adoption matrix of two statuses in one region: the entry from the state with the agent in
status `0` to the state with the agent in status `1` is the propensity `f_{01}^{(0)}(N)`. -/
example (f : Fin 2 → Fin 2 → Fin 1 → Counts 2 1 → ℝ) :
    adoptionMatrix f (unitCount 0 0) (unitCount 1 0) = f 0 1 0 (unitCount 0 0) := by
  have e1 : unitCount (ns := 2) (m := 1) 1 0 + unitCount 0 0 = unitCount 0 0 + unitCount 1 0 := by
    decide
  have e2 : ¬ (unitCount (ns := 2) (m := 1) 1 0 + unitCount 1 0 =
      unitCount 0 0 + unitCount 0 0) := by
    decide
  have e3 : unitCount (ns := 2) (m := 1) 1 0 ≠ unitCount 0 0 := by decide
  simp [adoptionMatrix, Fin.sum_univ_two, e1, e2, e3]

end DomainsTest.Biology.Epidemiology.AgentAdoptionGalerkin
