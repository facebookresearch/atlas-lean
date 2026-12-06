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

end MathlibExt.Geometry.SzemerediTrotter
