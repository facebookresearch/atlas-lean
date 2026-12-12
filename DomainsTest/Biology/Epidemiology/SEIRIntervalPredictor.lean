/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRIntervalPredictor
import Mathlib.Tactic.NormNum

/-! Tests for the interval predictor of the discrete-time SEIR model. -/

namespace DomainsTest.Biology.Epidemiology.SEIRIntervalPredictor

open Domains.Biology.Epidemiology.SEIRIntervalPredictor

/-- Rates for the tests. -/
private noncomputable def ρ₀ : Rates := ⟨1 / 4, 1 / 7, 1 / 10, 1 / 100⟩

/-- Lower rate bounds. -/
private noncomputable def ρLo : Rates := ⟨1 / 5, 1 / 8, 1 / 12, 1 / 200⟩

/-- Upper rate bounds. -/
private noncomputable def ρHi : Rates := ⟨1 / 3, 1 / 6, 1 / 8, 1 / 50⟩

/-- An initial state with total population `1`. -/
private noncomputable def x₀ : State := ⟨9 / 10, 1 / 20, 1 / 20, 0, 0⟩

/-- A trajectory with constant rates and contact numbers `p = 1 / 2`, `r = 1`. -/
private noncomputable def traj (t : ℕ) : State :=
  (fun s => step 1 (1 / 10) ρ₀ (1 / 2) 1 s)^[t] x₀

/-- One day of the model, computed by hand. -/
example : step 1 (1 / 10) ρ₀ (1 / 2) 1 x₀ =
    ⟨9 / 10 - 1 / 4 * (1 / 40 + 1 / 20) * (9 / 10),
      (1 - 11 / 10 * (1 / 7)) * (1 / 20) + 1 / 4 * (1 / 40 + 1 / 20) * (9 / 10),
      (1 - 1 / 10 - 1 / 100) * (1 / 20) + 1 / 7 * (1 / 20),
      1 / 10 * (1 / 20) + 1 / 10 * (1 / 7) * (1 / 20), 1 / 100 * (1 / 20)⟩ := by
  simp only [step, ρ₀, x₀, State.mk.injEq]
  norm_num

/-- The population stays `1` along the trajectory. -/
example (t : ℕ) : (traj t).total = 1 := by
  induction t with
  | zero => norm_num [traj, x₀, State.total]
  | succ t ih => rw [traj, Function.iterate_succ_apply', ← traj, step_total, ih]

/-- The hypotheses of `predictor_encloses` hold for a nondegenerate instance, with genuine intervals
for every rate, contact number and initial compartment, so the theorem applies to it: on every
day the predicted bounds enclose the trajectory and lie in `[0, 1]`. -/
example (t : ℕ) :
    let q := predictor 1 (1 / 10) 3 2 ρLo ρHi (fun _ => 1 / 4) (fun _ => 1) (fun _ => 1 / 2)
      (fun _ => 3 / 2) ⟨4 / 5, 0, 0, 0, 0⟩ ⟨1, 1 / 10, 1 / 10, 1 / 10, 1 / 10⟩ t
    q.1 ≤ traj t ∧ traj t ≤ q.2 ∧ State.const 0 ≤ q.1 ∧ q.1 ≤ State.const 1 ∧
      State.const 0 ≤ q.2 ∧ q.2 ≤ State.const 1 := by
  refine predictor_encloses (ρ := fun _ => ρ₀) (p := fun _ => 1 / 2) (r := fun _ => 1)
    one_pos (by norm_num) (fun t => ?_) ?_ (fun _ => ?_) ?_ (fun _ => ?_) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) ?_ (fun _ => ?_) ?_ ?_ t
  · rw [traj, Function.iterate_succ_apply', ← traj]
  · norm_num [traj, x₀, State.total]
  · simp only [Rates.le_def, ρLo, ρHi, ρ₀]
    norm_num
  · simp only [ρLo]
    norm_num
  all_goals
    try simp only [ρHi, State.le_def, State.const, traj, x₀, Function.iterate_zero_apply]
    norm_num

/-- Rate bounds `b = 1`, `σ = γ = μ = 0` for the counterexample below. -/
private def ρ₁ : Rates := ⟨1, 0, 0, 0⟩

/-- Initial state of the counterexample below. -/
private noncomputable def y₀ : State := ⟨1 / 2, 0, 1 / 2, 0, 0⟩

/-- The interval predictor of the counterexample below: exact rate bounds, contact bounds
`pLo = 0`, `pHi = 10`, `rLo = rHi = 0`, no delays, and exact initial bounds. -/
private noncomputable def badPredictor : ℕ → State × State :=
  predictor 1 0 0 0 ρ₁ ρ₁ (fun _ => 0) (fun _ => 10) (fun _ => 0) (fun _ => 0) y₀ y₀

/-- With contact numbers `p = r = 0` the trajectory from `y₀` stays at `y₀`. -/
example : step 1 0 ρ₁ 0 0 y₀ = y₀ := by
  simp only [step, ρ₁, y₀, State.mk.injEq]
  norm_num

/-- Without the ordering `pHi t ≤ rHi t` of the upper contact bounds, `predictor_encloses` fails,
although every other hypothesis holds for `badPredictor` and the constant trajectory `y₀`: the
actual contact numbers are `p = r = 0`, the rate bounds are exact, conditions (10) hold since
`rHi = 0`, and only the upper bound `pHi = 10` is loose. The lower susceptible prediction is
negative on day 1 and exceeds the actual `S = 1 / 2` on day 2. -/
example : (badPredictor 1).1.S = -2 ∧ (badPredictor 2).1.S = 8 := by
  norm_num [badPredictor, predictor, lowerStep, upperStep, ρ₁, y₀]

end DomainsTest.Biology.Epidemiology.SEIRIntervalPredictor
