/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.BellmanResidual
import Mathlib.Tactic.Abel

open ControlTheory

private def copyInput : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩
private def V (k : Nat) (x : Bool) : Int := (k : Int) + if x then 7 else 0
private def charge (k : Nat) (x u : Bool) : Int :=
  (if u then 2 else 0) + V k x - V (k + 1) u

private theorem copyResidual (k : Nat) (x u : Bool) :
    bellmanResidual copyInput charge V k x u = if u then 2 else 0 := by
  change (if u then 2 else 0) + V k x - V (k + 1) u + V (k + 1) u - V k x = _
  abel

-- The terminal term cancels the final potential, but the initial potential is retained.
example : finiteTrajectoryScore copyInput charge (V 2) true (fun _ => false) 2 = 7 := by
  rw [finiteTrajectoryScore_eq_initial_add_residuals]
  simp [copyResidual, V]

example (other : Nat → Bool) :
    finiteTrajectoryScore copyInput charge (V 2) true (fun _ => false) 2 ≤
      finiteTrajectoryScore copyInput charge (V 2) true other 2 := by
  apply finiteTrajectoryScore_optimal_of_zero_residual
  · intro k _ x u
    cases u <;> simp [copyResidual]
  · intro k _
    simp [copyResidual]

-- A selected run with one positive residual need not be optimal; the allowance is 2.
example : finiteTrajectoryScore copyInput charge (V 1) true (fun _ => true) 1 ≤
    finiteTrajectoryScore copyInput charge (V 1) true (fun _ => false) 1 + 2 := by
  simpa using finiteTrajectoryScore_le_of_residual_bounds copyInput charge V true
    (fun _ => true) (fun _ => false) 1 (fun _ => 2) (fun _ => 0)
    (fun _ _ => by simp [copyResidual]) (fun _ _ => by simp [copyResidual])
