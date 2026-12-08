/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SzemerediTrotter.PlanarSweep

namespace MathlibExt.Geometry.SzemerediTrotter

/-- The sweep bound is available for every sweep drawing under its name. -/
example (D : PlanarSweep.SweepDrawing) : D.edges.card ≤ 3 * D.vertices.card :=
  D.card_edges_le_three_mul

/-- The height function interpolates linearly between two points with different abscissae. -/
example : PlanarSweep.height (0, 0) (2, 4) 1 = 2 := by
  norm_num [PlanarSweep.height]

/-- For two points with the same abscissa the formula divides by zero and returns the first
ordinate; the height of a vertical line is not a geometric quantity. -/
example : PlanarSweep.height (0, 0) (0, 1) 1 = 0 := by
  simp [PlanarSweep.height]

end MathlibExt.Geometry.SzemerediTrotter
