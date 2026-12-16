/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bulk-surface Cdc42 model: definitions

The cytosolic space, the Laplace–Beltrami operator on a sphere and the total mass used by the
mass-conservation statement of `WantedExt.Biology.Cdc42BulkSurfaceWanted.totalMass_hasDerivAt_zero`.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.Cdc42BulkSurface

open MeasureTheory

/-- **Three-dimensional cytosolic space.** The Euclidean three-dimensional cytosolic space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- **Laplace–Beltrami operator on a sphere.** The Laplace–Beltrami operator on the radius-`R`
sphere, evaluated using a smooth ambient extension `h`. At `‖x‖ = R > 0`, `n = x / R` is the
outward unit normal and `ΔΓ h = Δ h - D²h(n,n) - (2/R) Dh(n)`. -/
noncomputable def surfaceLaplacian (R : ℝ) (h : Space → ℝ) (x : Space) : ℝ :=
  let n := R⁻¹ • x
  Laplacian.laplacian h x - iteratedFDeriv ℝ 2 h x ![n, n] -
    (2 / R) * fderiv ℝ h x n

/-- **Total Cdc42 mass of the bulk-surface model.** Bulk mass plus membrane mass. The membrane
area integral is parametrized by the unit sphere with Mathlib's area measure and the
radius-squared area scaling. -/
noncomputable def totalMass (R : ℝ) (G A I : ℝ → Space → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Metric.ball (0 : Space) R, G t x) +
    R ^ 2 * ∫ y : Metric.sphere (0 : Space) 1,
      (A t (R • (y : Space)) + I t (R • (y : Space)))
      ∂(volume : Measure Space).toSphere

end Domains.Biology.Dynamics.Cdc42BulkSurface
