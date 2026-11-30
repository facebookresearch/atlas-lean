/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.MonotoneFeedbackEquilibria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the fixed-point and equilibrium correspondence -/

namespace MonotoneFeedbackEquilibriaTest

open WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

noncomputable section

local notation "State" => Fin 1 → ℝ

private def state (z : ℝ) : State := fun _ => z

private def characteristic (u : ℝ) : State := state (2 * u)

local notation "fixedInputs" => ({-(1 / 2), 0, 1 / 2} : Set ℝ)
local notation "equilibriumStates" => ({state (-1), state 0, state 1} : Set State)

private theorem state_eq_iff {x : State} {z : ℝ} : x = state z ↔ x 0 = z := by
  constructor
  · intro hx
    exact congrFun hx 0
  · intro hx
    funext i
    rw [Subsingleton.elim i 0]
    exact hx

private theorem cube_eq_self (z : ℝ) : z ^ 3 = z ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  constructor
  · intro hz
    have hfactor : z * ((z + 1) * (z - 1)) = 0 := by nlinarith only [hz]
    rcases mul_eq_zero.mp hfactor with hzero | hrest
    · exact Or.inr (Or.inl hzero)
    rcases mul_eq_zero.mp hrest with hneg | hpos
    · exact Or.inl (by linarith only [hneg])
    · exact Or.inr (Or.inr (by linarith only [hpos]))
  · rintro (rfl | rfl | rfl) <;> norm_num

-- Specify the one-dimensional fixture through public projections: the state and input
-- spaces are unrestricted, the field is 2u - x, and the readout is x³/2.
variable (sys : IOSystem 1) (hX : sys.X = Set.univ) (hU : sys.U = Set.univ)
  (hf : ∀ x u, sys.f x u = state (2 * u - x 0))
  (hh : ∀ x, sys.h x = (x 0) ^ 3 / 2)

include hU hh in
private theorem fixedPoints_eq :
    {u | u ∈ sys.U ∧ sys.h (characteristic u) = u} = fixedInputs := by
  ext u
  simp only [Set.mem_ofPred_eq, hU, Set.mem_univ, true_and, hh, characteristic, state,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hu
    have hcube : (2 * u) ^ 3 = 2 * u := by
      calc
        (2 * u) ^ 3 = u * 2 := (div_eq_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mp hu
        _ = 2 * u := mul_comm _ _
    rcases (cube_eq_self (2 * u)).mp hcube with hneg | hzero | hpos
    · exact Or.inl (by linarith only [hneg])
    · exact Or.inr (Or.inl (by linarith only [hzero]))
    · exact Or.inr (Or.inr (by linarith only [hpos]))
  · rintro (rfl | rfl | rfl) <;> norm_num

include hX hf hh in
private theorem equilibria_eq :
    {x | x ∈ sys.X ∧ sys.f x (sys.h x) = 0} = equilibriumStates := by
  ext x
  have hfield : sys.f x (sys.h x) = 0 ↔ (x 0) ^ 3 = x 0 := by
    rw [hf, hh]
    have hzero : (0 : State) = state 0 := rfl
    rw [hzero, state_eq_iff]
    change 2 * ((x 0) ^ 3 / 2) - x 0 = 0 ↔ (x 0) ^ 3 = x 0
    constructor <;> intro hx <;> linarith only [hx]
  simpa only [Set.mem_ofPred_eq, hX, Set.mem_univ, true_and, hfield, Set.mem_insert_iff,
    Set.mem_singleton_iff, state_eq_iff] using cube_eq_self (x 0)

-- Verify all three pairs in both directions without the theorem under test.
example : (characteristic (-(1 / 2)) = state (-1) ∧ sys.h (state (-1)) = -(1 / 2)) ∧
    (characteristic 0 = state 0 ∧ sys.h (state 0) = 0) ∧
    (characteristic (1 / 2) = state 1 ∧ sys.h (state 1) = 1 / 2) := by
  norm_num [characteristic, hh, state]

-- Check the public theorem against the independently computed sets.
example (hmono : sys.IsMonotone) (hk : sys.IsNondegenerateCharacteristic characteristic) :
    Set.BijOn characteristic fixedInputs equilibriumStates := by
  rw [← fixedPoints_eq sys hU hh, ← equilibria_eq sys hX hf hh]
  apply bijOn_fixedPoints_equilibria sys hmono hk
  intro x _
  rw [hU]
  exact Set.mem_univ (sys.h x)

end

end MonotoneFeedbackEquilibriaTest
