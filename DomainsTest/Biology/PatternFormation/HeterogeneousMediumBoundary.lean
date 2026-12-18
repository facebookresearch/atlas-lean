/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.HeterogeneousMediumBoundary

/-! Tests for the slender-layer computations: the activator profile at the outer wall, its
vanishing flux there, the bound on its interface value from a bounded interface flux, and the
inhibitor with no transverse flux. -/

open Real Set

namespace DomainsTest.Biology.PatternFormation.HeterogeneousMediumBoundary

open Domains.Biology.PatternFormation.HeterogeneousMediumBoundary

/-- At the outer wall the layer profile takes the value `R + A`. -/
theorem exteriorActivator_outer (R A c F : ℝ) : exteriorActivator R A c F F = R + A := by
  simp [exteriorActivator]

/-- With zero amplitude the layer profile is the exterior level everywhere. -/
theorem exteriorActivator_zero_amplitude (R c F ζ : ℝ) : exteriorActivator R 0 c F ζ = R := by
  simp [exteriorActivator]

/-- The flux of the layer profile at the interface `ζ = 0` is `-A c sinh(c F)`; at `A = 1`,
`c = 1`, `F = 1` it is `-sinh 1`. -/
theorem deriv_exteriorActivator_interface (R : ℝ) :
    deriv (exteriorActivator R 1 1 1) 0 = -sinh 1 := by
  rw [deriv_exteriorActivator]
  norm_num

/-- An interface flux of at most `1` pins the interface value to within
`1 / tanh 1` of the exterior level, at `c = F = 1`. -/
theorem abs_interface_sub_le_unit {R A : ℝ}
    (hflux : |deriv (exteriorActivator R A 1 1) 0| ≤ 1) :
    |exteriorActivator R A 1 1 0 - R| ≤ 1 / tanh 1 := by
  have h := abs_interface_sub_le_of_flux_le (R := R) (A := A) (c := 1) (F := 1) (M := 1)
    one_pos one_pos hflux
  simpa using h

/-- A transversally constant inhibitor has no flux anywhere in the layer, in particular at the
interface: the instance of `transverse_deriv_eq_zero_of_no_flux` for the zero derivative. -/
theorem transverse_deriv_zero_const : ∀ s ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => (0 : ℝ)) s = 0 :=
  transverse_deriv_eq_zero_of_no_flux zero_le_one continuousOn_const
    (fun s _ => (hasDerivWithinAt_const s _ 0)) rfl

end DomainsTest.Biology.PatternFormation.HeterogeneousMediumBoundary
