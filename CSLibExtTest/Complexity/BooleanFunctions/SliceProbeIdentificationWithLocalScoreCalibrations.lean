/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.BooleanFunctions.SliceProbeIdentificationWithLocalScoreCalibrations
meta import CSLibExt.Complexity.BooleanFunctions.SliceProbeIdentificationWithLocalScoreCalibrations

import Mathlib.Tactic
open SliceCalibration Finset Polynomial

example (U : Finset (Fin 4)) : score U 2 (fun S => (S.card : ℚ)) := by
  classical
  refine ⟨fun A => if A = ∅ then X else 0,?_,?_⟩
  · intro A _; by_cases h : A = ∅ <;> simp [h]
  · intro S _; rw [sum_eq_single ∅]
    · simp
    · intro A _ ne; simp [ne]
    · simp

private def drift (t : ℕ) := if t = 0 ∨ t = 4 then 0 else if t = 2 then 1 else 2
example (f : Finset (Fin 4) → ℚ) (deg : score univ 2 f) (data : invisible univ drift f) :
    ∀ S ⊆ univ, f S = 0 := by
  apply identify univ 1 (by decide) drift _ f deg data
  intro j h; interval_cases j <;> decide

example : ∃ f : Finset (Fin 4) → ℚ, score univ 2 f ∧
    invisible univ (fun t => if t = 0 ∨ t = 4 then 0 else 2) f ∧ ∃ S ⊆ univ, f S ≠ 0 := by
  apply ambiguity univ 1 (by decide) _ 1 (by decide); decide
