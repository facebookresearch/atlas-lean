/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RegenerationProcess
import Mathlib.Tactic.NormNum

/-!
# Tests for the regeneration process

With all three rates `1`: the first steady-state frequencies are `1/2, 1/4, 1/8`; doubling them
gives a steady state of total frequency `2`; all of the frequency on the wild type is no steady
state; the steady state of total frequency `1` is unique; the frequencies halve from class `2` to
class `3`; and the forward flux out of class `3` is `1/16`.
-/

open Domains.Biology.PopulationGenetics.RegenerationProcess

namespace DomainsTest.Biology.PopulationGenetics.RegenerationProcess

/-- With all rates `1`, the first steady-state frequencies are `1/2`, `1/4` and `1/8`. -/
example : steadyState 1 1 1 0 = 1 / 2 ∧ steadyState 1 1 1 1 = 1 / 4 ∧
    steadyState 1 1 1 2 = 1 / 8 := by
  norm_num [steadyState]

/-- Doubling the frequencies gives a steady state, of total frequency `2`. -/
example : IsSteadyState 1 1 1 ((2 : ℝ) • steadyState 1 1 1) ∧
    HasSum (fun i => 2 * steadyState 1 1 1 i) 2 := by
  refine ⟨(isSteadyState_iff one_pos one_pos one_pos).2 ⟨2, rfl⟩, ?_⟩
  simpa using (hasSum_steadyState (w := 1) (u := 1) (v := 1) one_pos one_pos one_pos).mul_left 2

/-- All of the frequency on the wild type is no steady state: class `1` gains `w x_0 = 1`. -/
example : ¬ IsSteadyState 1 1 1 (fun i => if i = 0 then 1 else 0) := by
  intro h
  have h1 := h 1
  norm_num [netFlow] at h1

/-- A steady state of total frequency `1` is `steadyState 1 1 1`. -/
example (x : ℕ → ℝ) (hx : IsSteadyState 1 1 1 x) (h1 : HasSum x 1) : x = steadyState 1 1 1 :=
  (existsUnique_steadyState one_pos one_pos one_pos).unique ⟨hx, h1⟩
    ⟨(isSteadyState_iff one_pos one_pos one_pos).2 ⟨1, (one_smul ℝ _).symm⟩,
      hasSum_steadyState one_pos one_pos one_pos⟩

/-- The frequencies halve from class `2` to class `3`. -/
example : steadyState 1 1 1 3 = 1 / 2 * steadyState 1 1 1 2 := by
  rw [steadyState_succ (by norm_num : 1 ≤ 2)]
  norm_num

/-- The forward flux out of class `3` is `1 · (1/2) · (1/2)³ = 1/16`, with reciprocal `16`. -/
example : 1 * steadyState 1 1 1 3 = 1 / 16 ∧ (1 * steadyState 1 1 1 3)⁻¹ = 16 := by
  have h := forwardFlux_steadyState (w := 1) (u := 1) (v := 1) one_pos one_pos one_pos
    (by norm_num : 1 ≤ 3)
  exact ⟨by rw [h.1]; norm_num, by rw [h.2]; norm_num⟩

end DomainsTest.Biology.PopulationGenetics.RegenerationProcess
