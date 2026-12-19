/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryPerturbation
import Mathlib.Tactic.NormNum

open ControlTheory

private def gain : Nat → NNReal
  | 0 => 2
  | 1 => 0
  | _ => 3

private def defect : Nat → NNReal
  | 0 => 4
  | 1 => 5
  | _ => 2

-- Step one forgets both the initial mismatch and the defect at step zero.
example (initial : NNReal) : perturbationBudget gain defect initial 2 = 5 :=
  perturbationBudget_reset gain defect initial 1 rfl

-- Step two multiplies just the surviving defect, then adds its own defect unweighted.
example (initial : NNReal) : perturbationBudget gain defect initial 3 = 17 := by
  rw [perturbationBudget, perturbationBudget_reset gain defect initial 1 rfl]
  norm_num [gain, defect]

-- A copy-input system erases any state mismatch in one step, but input mismatch remains.
example {X : Type*} [PseudoMetricSpace X] (x y : X) (u v : Nat → X) :
    let S : Cslib.FLTS X X := ⟨fun _ b => b⟩
    nndist (trajectory S x u 1) (trajectory S y v 1) ≤ nndist (u 0) (v 0) := by
  let S : Cslib.FLTS X X := ⟨fun _ b => b⟩
  have bound := nndist_trajectory_le_perturbationBudget S x y u v
    (fun _ => 0) (fun k => nndist (u k) (v k)) 1
    (fun k _ => by change nndist (u k) (u k) ≤ _; simp)
    (fun _ _ => le_rfl) 1 le_rfl
  rw [perturbationBudget_reset (fun _ => 0) (fun k => nndist (u k) (v k))
    (nndist x y) 0 rfl] at bound
  exact bound
