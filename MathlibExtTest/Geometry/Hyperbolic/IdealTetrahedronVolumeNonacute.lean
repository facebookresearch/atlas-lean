/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolumeNonacute

open Real MeasureTheory UpperHalfSpace MathlibExt.Hyperbolic
  MathlibExt.Hyperbolic.InscribedPolygon MathlibExt.Hyperbolic.UpperHalfSpace

namespace MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronVolumeNonacute

/-- The ideal tetrahedron over the right isosceles triangle `1, i, -1` has volume `2 Л(π/4)`. -/
example : hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 4) (π / 4) (π / 2))) =
    ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
  rw [hyperbolicVolume_idealTetrahedron_of_right (by positivity) (by positivity) (by ring),
    lobachevsky_pi_div_two]
  congr 1; ring

/-- An obtuse triangle with angles `π/6, 2π/3, π/6`. -/
example : hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 6) (π / 6) (2 * π / 3))) =
    ENNReal.ofReal (2 * lobachevsky (π / 6) + lobachevsky (2 * π / 3)) := by
  rw [hyperbolicVolume_idealTetrahedron_of_obtuse (by positivity) (by positivity)
    (by linarith [pi_pos]) (by ring)]
  congr 1; ring

/-- The general formula in terms of the Euclidean angles of the base triangle, here for an obtuse
triangle. -/
example : hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 8) (π / 4) (5 * π / 8))) =
    ENNReal.ofReal
      (lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * (π / 8))) (circleMap 0 1 0)
          (circleMap 0 1 (2 * (π / 8) + 2 * (π / 4)))) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * (π / 8) + 2 * (π / 4)))
          (circleMap 0 1 (2 * (π / 8))) (circleMap 0 1 0)) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 0)
          (circleMap 0 1 (2 * (π / 8) + 2 * (π / 4))) (circleMap 0 1 (2 * (π / 8))))) :=
  hyperbolicVolume_idealTetrahedron (by positivity) (by positivity) (by positivity)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by ring)

end MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronVolumeNonacute
