/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ParticlePairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.Dynamics.ParticlePairing

open Domains.Biology.Dynamics.ParticlePairing
open scoped NNReal

private def low : State (fun _ : Fin 1 => 1) 1 := ⟨fun _ => 0, by decide⟩

private def high : State (fun _ : Fin 1 => 1) 1 := ⟨fun _ => 1, by decide⟩

-- A split releases one particle and one agent; pairing uses the agent again.
example : freeAgents low = 0 ∧ freeAgents high = 1 := by decide

example : jumpRate (fun _ => 2) (fun _ => 3) low high = 3 := by
  classical
  norm_num [jumpRate, low, high, Fin.sum_univ_one]

example : jumpRate (fun _ => 2) (fun _ => 3) high low = 2 := by
  classical
  norm_num [jumpRate, low, high, freeAgents, Fin.sum_univ_one]

example : jumpRate (fun _ => 2) (fun _ => 3) high high = 0 := by
  classical
  norm_num [jumpRate, high, Fin.sum_univ_one]

private def allBound : State (fun _ : Fin 2 => 1) 2 := ⟨fun _ => 0, by decide⟩

private def allFree : State (fun _ : Fin 2 => 1) 2 := ⟨fun _ => 1, by decide⟩

-- The model has no transition that splits both pairs at once.
example : jumpRate (fun _ => 2) (fun _ => 3) allBound allFree = 0 := by
  classical
  have h (j : Fin 2) : ¬ ∀ k : Fin 2, k ≠ j → allFree.val k = allBound.val k := by
    revert j
    decide
  simp [jumpRate, h]

-- At this nonequilibrium state, splits add free particles of type 0. The averaged pairing
-- term removes the same total from type 1.
example : overloadedDrift (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun _ => 1) (fun _ => 1)
    ![0, 1 / 2] = ![1 / 2, -(1 / 2)] := by
  funext j
  fin_cases j <;> norm_num [overloadedDrift, Fin.sum_univ_two]

end DomainsTest.Biology.Dynamics.ParticlePairing
