/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour

/-! # Finite-radius fractions for singleton sphere packings in four dimensions -/

public section

open MeasureTheory Metric

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- **Covered fraction for a singleton packing.** For a singleton packing in four-dimensional
Euclidean space and any positive real observation radius `r`, there is a radius witness with
value `r`. At each observation center, the covered fraction is the volume fraction of its
observation ball lying in the single closed packed ball. -/
lemma exists_finiteRadiusDensity_of_centers_singleton (P : Packing) {c : Space}
    (hc : P.centers = {c}) {r : ℝ} (hr : 0 < r) :
    ∃ R : PositiveRadius, (R : ℝ) = r ∧ ∀ p : Space,
      finiteRadiusDensity P p R =
        volume (closedBall c P.radius ∩ ball p r) / volume (ball p r) := by
  refine ⟨⟨r, hr⟩, rfl, fun p ↦ ?_⟩
  simp [finiteRadiusDensity, coveredBallFraction, packingRegion, hc, packedBall]

end MathlibExt.Geometry.SpherePackingDensityFourWanted
