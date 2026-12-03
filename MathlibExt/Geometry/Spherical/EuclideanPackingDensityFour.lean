/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour
public import MathlibExt.Geometry.Spherical.EuclideanPackingDensity

/-!
# Comparison with four-dimensional sphere packings

At half the separation of a four-dimensional Euclidean packing, replacing the open packed
balls by closed ones changes the occupied region only on a null set. The finite-radius
fractions at the origin therefore agree for every positive observation radius.

## References

* `MathlibExt.Geometry.SpherePackingDensityFour`, for the four-dimensional radius convention
  and the finite-radius fraction using closed packed balls.
-/

public section

open Filter MeasureTheory Metric Set

namespace MathlibExt.Geometry

namespace SpherePackingDensityFourWanted

/-- **Recovering the four-dimensional covered volume.** At any observation center and positive
observation radius, multiplying the covered fraction by the observation ball's volume recovers
its volume covered by the union of the closed packed balls. -/
lemma finiteRadiusDensity_mul_volume_ball (P : Packing) (p : Space) (R : PositiveRadius) :
    finiteRadiusDensity P p R * volume (ball p R) =
      volume ((⋃ c ∈ P.centers, closedBall c P.radius) ∩ ball p R) := by
  simp only [finiteRadiusDensity, coveredBallFraction, packingRegion, packedBall,
    ENNReal.div_mul_cancel (observationVolume_ne_zero p R) (observationVolume_ne_top p R)]

end SpherePackingDensityFourWanted

namespace EuclideanPacking

open SpherePackingDensityFourWanted (finiteRadiusDensity_mul_volume_ball observationVolume_ne_zero
  observationVolume_ne_top)

/-- **Comparison with four-dimensional packed-ball radii.** A separated-center packing in
$\mathbb{R}^4$ gives a packing with the same centers and packed-ball radius $s/2$ in
`SpherePackingDensityFour`. For every positive observation radius their finite-radius
fractions at the origin agree: including the countably many sphere boundaries does not change
the volume. This compares the fractions at the origin, not a supremum over observation centers. -/
lemma exists_packingFour (P : EuclideanPacking 4) :
    ∃ Q : SpherePackingDensityFourWanted.Packing,
      Q.centers = P.centers ∧ Q.radius = P.separation / 2 ∧
      ∀ R : SpherePackingDensityFourWanted.PositiveRadius,
        SpherePackingDensityFourWanted.finiteRadiusDensity Q 0 R = P.densityAtRadius R := by
  let Q : SpherePackingDensityFourWanted.Packing :=
    ⟨P.separation / 2, half_pos P.separation_pos, P.centers, P.pairwiseDisjoint_ball⟩
  refine ⟨Q, rfl, rfl, fun R ↦ ?_⟩
  apply (ENNReal.mul_left_inj (observationVolume_ne_zero 0 R) (observationVolume_ne_top 0 R)).mp
  rw [finiteRadiusDensity_mul_volume_ball, P.densityAtRadius_mul_volume_ball R.property]
  apply measure_congr
  have : Countable P.centers := P.centers_countable.to_subtype
  have hclosed : (⋃ c ∈ Q.centers, closedBall c Q.radius) =
      ⋃ c : P.centers, closedBall c.val (P.separation / 2) := by
    change (⋃ c ∈ P.centers, closedBall c (P.separation / 2)) = _
    rw [iUnion_subtype]
  have hopen : P.occupiedRegion = ⋃ c : P.centers, ball c.val (P.separation / 2) := by
    rw [occupiedRegion, Metric.thickening_eq_biUnion_ball, iUnion_subtype]
  rw [hclosed, hopen]
  refine (EventuallyEqSet.countable_iUnion fun c ↦ ?_).inter .rfl
  rw [ae_eq_set, closedBall_sdiff_ball, sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  exact ⟨Measure.addHaar_sphere_of_ne_zero volume c.val (half_pos P.separation_pos).ne', rfl⟩

end EuclideanPacking

end MathlibExt.Geometry
