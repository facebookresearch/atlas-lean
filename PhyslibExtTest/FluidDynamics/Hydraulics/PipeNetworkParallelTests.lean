/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel
import Mathlib.Tactic.NormNum

open FluidDynamics.Hydraulics.PipeNetwork

-- With no pipes the imposed terminal flow must be zero, but the drop is unrestricted.
example (d Q : ℝ) (R q : Fin 0 → ℝ) :
    IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ↔ Q = 0 := by
  rw [pipeFlowEquations_parallel_iff]
  simp

-- One pipe carrying -2 at resistance 3 gives a drop of -12, not +12.
example : IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -2 else 2) (fun v => if v then 0 else -12) := by
  have h := (pipeFlowEquations_parallel_iff (fun _ : Unit => 3) (fun _ => -2) (-12) (-2)).2
    ⟨by norm_num [abs_of_nonpos], by simp⟩
  norm_num at h
  exact h

-- The same branch flow cannot satisfy continuity at a different terminal flow.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -1 else 1) (fun v => if v then 0 else -12) := by
  intro h
  have hsum := ((pipeFlowEquations_parallel_iff _ _ (-12) (-1)).1 (by simpa using h)).2
  norm_num at hsum
