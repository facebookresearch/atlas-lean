/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ProjectionResidual
import Mathlib.Tactic.NormNum

/-! # A two-edge test separating exit origins and destinations -/

open ProbabilityTheory.FiniteProjection

-- One retained state, two channels to the same outside state. The destinations, not the
-- origin, carry the nonzero test value. Redirecting both channels gives zero action.
example (f : ℕ → ℝ) :
    currentAction {false, true} (fun _ ↦ 0) (fun _ ↦ 1) (fun e ↦ if e then 2 else 3) f =
      5 * (f 1 - f 0) := by
  let S : Finset ℕ := {0}
  let l : S := ⟨0, by simp [S]⟩
  have h := residual_eq_exit_sum (S := S) (l := l) (a := fun _ : Bool ↦ l)
    (b := fun _ ↦ 1) (E := {false, true}) (w := fun e ↦ if e then 2 else 3) f (by
      simp [currentAction, S, l])
  calc
    _ = _ := h
    _ = _ := by simp [S, l]; ring
