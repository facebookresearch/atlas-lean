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

/-- The master equation for agents of one status in two regions, without adoptions, at the count
matrix with one agent in region `1`: the inflow from the state with the agent in region `0` at
rate `λ^{(01)}`, and the exchange with the states with two agents in region `1` at rate `λ^{(10)}`
(the term of the state with no agent in region `1` has a truncated count matrix). -/
example (lam : Fin 1 → Fin 2 → Fin 2 → ℝ) (P : Counts 1 2 → ℝ) :
    masterRhs lam (fun _ _ _ _ => 0) P (unitCount 0 1) =
      lam 0 0 1 * P (unitCount 0 0) +
        lam 0 1 0 * (2 * P (unitCount 0 1 + unitCount 0 1) - P (unitCount 0 1)) := by
  have e1 : unitCount (ns := 1) (m := 2) 0 1 + unitCount 0 0 - unitCount 0 1 = unitCount 0 0 := by
    decide
  have e2 : unitCount (ns := 1) (m := 2) 0 1 + unitCount 0 1 - unitCount 0 0 =
      unitCount 0 1 + unitCount 0 1 := by decide
  simp [masterRhs, Fin.sum_univ_two, e1, e2, unitCount]
  norm_num

/-- A first-order adoption rate vanishes unless the agent has the status `i`. -/
example {𝕏 : Type*} {ns na : ℕ} (γ : Fin ns → Fin ns → 𝕏 → ℝ) (a : Fin na) (i j : Fin ns)
    (y : AgentState 𝕏 na ns) (h : y.2 a ≠ i) : firstOrderRate γ a i j y = 0 := by
  simp [firstOrderRate, h]

/-- The adoption operator for one agent of two statuses in the state `(x, status 0)`:
`(𝒢 f)(x, 0) = -γ_{01}(x) f(x, 0) + γ_{10}(x) f(x, 1)`. -/
example {𝕏 : Type*} [MeasurableSpace 𝕏] (γ : Fin 2 → Fin 2 → 𝕏 → ℝ)
    (f : AgentState 𝕏 1 2 → ℝ) (x : Fin 1 → 𝕏) :
    adoptionOp (firstOrderRate γ) f (x, fun _ => 0) =
      -(γ 0 1 (x 0) * f (x, fun _ => 0)) + γ 1 0 (x 0) * f (x, fun _ => 1) := by
  have h : Function.update (fun _ : Fin 1 => (0 : Fin 2)) 0 1 = fun _ => 1 := by
    funext a; fin_cases a; simp
  simp [adoptionOp, firstOrderRate, Fin.sum_univ_two, h]

end DomainsTest.Biology.Epidemiology.AgentAdoptionGalerkin
