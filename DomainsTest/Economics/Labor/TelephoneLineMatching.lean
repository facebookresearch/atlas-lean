/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.TelephoneLineMatching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the telephone-line matching process

The rates and steady states of telephone-line matching processes: values for two processes with
explicit parameters, and for a general process the contact rate at `v₀` as the arrival rate times
`v₀`, the matching rate as `p` times the contact rate and at most the contact rate for `v₀ ≥ 0`, and
the contact rate at `v₀ = v` and at `v₀ = 0`.
-/

@[expose] public noncomputable section

open Domains.Economics.Labor.TelephoneLineMatching

namespace DomainsTest.Economics.Labor.TelephoneLineMatching

/-- The process with `u = v = α = γ = 1` and `p = 1/2`. -/
def unitProcess : Process where
  u := 1
  v := 1
  α := 1
  γ := 1
  p := 1 / 2
  u_pos := one_pos
  v_pos := one_pos
  α_pos := one_pos
  γ_pos := one_pos
  p_pos := by norm_num
  p_le_one := by norm_num

/-- For `unitProcess`, the arrival rate is `1`. -/
example : unitProcess.arrivalRate = 1 := by
  norm_num [Process.arrivalRate, unitProcess]

/-- For `unitProcess`, `v₀ = 1/2` is a steady state. -/
example : unitProcess.IsSteadyState (1 / 2) := by
  refine ⟨by norm_num, by norm_num [unitProcess], ?_⟩
  norm_num [Process.arrivalRate, unitProcess]

/-- For `unitProcess` at `v₀ = 1/2`, the contact rate is `1/2` and the matching rate is `1/4`,
which is `p α u γ v / (α u + γ v)` for these parameters. -/
example : unitProcess.contactRate (1 / 2) = 1 / 2 ∧ unitProcess.matchingRate (1 / 2) = 1 / 4 ∧
    unitProcess.matchingRate (1 / 2) =
      unitProcess.p * (unitProcess.α * unitProcess.u * (unitProcess.γ * unitProcess.v)) /
        (unitProcess.α * unitProcess.u + unitProcess.γ * unitProcess.v) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Process.contactRate, Process.matchingRate, unitProcess]

/-- The process with `u = 2`, `v = 1`, `α = 1`, `γ = 3` and `p = 1`. -/
def sampleProcess : Process where
  u := 2
  v := 1
  α := 1
  γ := 3
  p := 1
  u_pos := two_pos
  v_pos := one_pos
  α_pos := one_pos
  γ_pos := by norm_num
  p_pos := one_pos
  p_le_one := le_rfl

/-- For `sampleProcess`, `v₀ = 3/5` is a steady state, at which the contact rate and the matching
rate are both `6/5`, and the contact rate is `α u γ v / (α u + γ v)` for these parameters. -/
example : sampleProcess.IsSteadyState (3 / 5) ∧ sampleProcess.contactRate (3 / 5) = 6 / 5 ∧
    sampleProcess.matchingRate (3 / 5) = 6 / 5 ∧
    sampleProcess.contactRate (3 / 5) =
      sampleProcess.α * sampleProcess.u * (sampleProcess.γ * sampleProcess.v) /
        (sampleProcess.α * sampleProcess.u + sampleProcess.γ * sampleProcess.v) := by
  refine ⟨⟨by norm_num, by norm_num [sampleProcess], ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Process.arrivalRate, Process.contactRate, Process.matchingRate, sampleProcess]

/-- The contact rate at `v₀` is the arrival rate times `v₀`. -/
example (P : Process) (v₀ : ℝ) : P.contactRate v₀ = P.arrivalRate * v₀ := by
  simp only [Process.contactRate, Process.arrivalRate]
  ring

/-- The matching rate at `v₀` is `p` times the contact rate at `v₀`. -/
example (P : Process) (v₀ : ℝ) : P.matchingRate v₀ = P.p * P.contactRate v₀ := rfl

/-- For `v₀ ≥ 0`, the matching rate at `v₀` is at most the contact rate at `v₀`. -/
example (P : Process) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) : P.matchingRate v₀ ≤ P.contactRate v₀ := by
  have h : 0 ≤ P.contactRate v₀ :=
    div_nonneg (mul_nonneg (mul_nonneg P.α_pos.le P.u_pos.le) hv₀) P.v_pos.le
  calc P.matchingRate v₀ = P.p * P.contactRate v₀ := rfl
    _ ≤ 1 * P.contactRate v₀ := mul_le_mul_of_nonneg_right P.p_le_one h
    _ = P.contactRate v₀ := one_mul _

/-- At `v₀ = v`, the contact rate is `α u`. -/
example (P : Process) : P.contactRate P.v = P.α * P.u := by
  simp only [Process.contactRate]
  field_simp [P.v_pos.ne']

/-- At `v₀ = 0`, the contact rate is `0`. -/
example (P : Process) : P.contactRate 0 = 0 := by
  simp [Process.contactRate]

end DomainsTest.Economics.Labor.TelephoneLineMatching
