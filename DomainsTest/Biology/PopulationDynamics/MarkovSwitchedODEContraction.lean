/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MarkovSwitchedODEContraction

/-! # Constant-environment trajectories for the switched ODE -/

open MarkovSwitchedODE

-- Both signs of a constant drift are allowed, and the norm bound is sharp.
example (b x : ℝ) : IsTrajectory (fun (_ : Unit) (u : ℝ) => b * u) (fun _ => ()) x
    (fun t => Real.exp (b * t) * x) := by
  refine ⟨by simp, (by fun_prop), fun t _ => ?_⟩
  convert ((((hasDerivAt_id t).const_mul b).exp).mul_const x).hasDerivWithinAt using 1 <;>
    simp [mul_comm, mul_left_comm]
