/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.TwoStreamSchwarzschild
import Mathlib.Tactic.NormNum

/-!
# Two-stream grey Schwarzschild equations checks

Concrete consumers of `PhyslibExt.EarthScience.TwoStreamSchwarzschild`: the trivial all-zero
solution (zero blackbody flux, zero fluxes), which is a solution, is in pure radiative
equilibrium, and meets the surface boundary condition with zero absorbed solar flux; and the
Eddington scaling at a concrete optical depth.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. The trivial all-zero solution

## iv. References

- `PhyslibExt.EarthScience.TwoStreamSchwarzschild`
-/

open EarthScience.TwoStreamSchwarzschild

/-- The all-zero profiles solve the equations with zero temperature: both derivatives are
`0 - 0 = 0`. -/
example : IsSolution (0 : ℝ) (fun _ => (0 : ℝ)) (1 : ℝ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) where
  hasDerivWithinAt_Ip := fun τ _ => by
    simpa using (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt
  hasDerivWithinAt_Im := fun τ _ => by
    simpa using (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt

/-- The net flux of the all-zero profiles is identically `0`. -/
example : netFlux (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
  funext τ; simp [netFlux]

/-- The all-zero profiles are in pure radiative equilibrium: the net flux `0` has derivative
`0`. -/
example : IsPureRadiativeEquilibrium (1 : ℝ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
  intro τ _
  have h : netFlux (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext τ; simp [netFlux]
  rw [h]
  exact (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt

/-- The all-zero profiles meet the surface boundary condition with zero surface temperature
and zero absorbed solar flux. -/
example :
    IsSurfaceBoundaryCondition (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ)
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) where
  Bs_eq := by norm_num
  Im_zero := rfl
  Ip_surface := rfl
  surface_balance := by norm_num

/-- The Eddington scaling at `τv = 2` gives `τ = 3`. -/
example : eddingtonOpticalDepth (2 : ℝ) = 3 := by
  unfold eddingtonOpticalDepth; norm_num
