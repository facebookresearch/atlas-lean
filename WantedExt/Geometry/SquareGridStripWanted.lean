/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Convex.SquareGridStrip

/-! # The per-strip cell-count bound -/

@[expose] public section

namespace MathlibExt.Geometry.SquareGridCell

/-- **A strip between two grid cells meets few cell interiors.** In a square grid with `k`
rows and `k` columns, the real convex hull of the union of two closed cells meets the interiors
of at most `4 * k` cells. The count uses open coordinate intervals on both axes, so a boundary
contact alone does not count. The grid is represented by unit cells in `[0, k]²`; similarities
preserve convex hulls and cell interiors. When `k = 0`, there are no choices of the two indices.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §2, p. 9:6, verification of Claim 12,
https://doi.org/10.4230/LIPIcs.GD.2024.9. This is the per-strip estimate about the hull of two
cells, not Claim 12's aggregate estimate for the boundary segments of multiple strips. -/
public theorem_wanted card_cellsMeetingStrip_le (k : ℕ) (a b : SquareGridCell k) :
    (a.cellsMeetingStrip b).card ≤ 4 * k

end MathlibExt.Geometry.SquareGridCell
