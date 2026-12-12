/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import WantedExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted
public import WantedExt.Geometry.SteinerPolynomialRootBoundsOWR1394Problem001Wanted

@[expose] public section

namespace MathlibExt.Geometry.CircularityOfConvexPartitionWanted

open MeasureTheory
open MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted (IsConvexPolygon)
open MathlibExt.Geometry.SteinerPolynomialRootBoundsOWR1394Problem001Wanted
  (circumradius inradius)

/-- The circularity of a finite nonempty convex partition `pieces` of a positive-area planar
polygonal region `Q` is
`Γ(pieces) = max_{P ∈ pieces} (circumradius P / inradius P)`, represented by `Finset.sup'`.
Each piece is a closed convex polygon of positive area, their union is `Q`, and distinct
pieces have disjoint interiors. A convex polygon is a finite convex hull with nonempty
interior, using `IsConvexPolygon`. The ambient polygonal region is represented here as the
union of the pieces; it is not required to be convex. Piece vertices are unrestricted.
The circumradius and inradius are respectively the infimum of enclosing closed-disk radii
and supremum of contained closed-disk radii, with independently chosen centers.

Source: Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I:
Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry
(2003), §1.1; full version https://arxiv.org/abs/cs/0304023v1, §1.1. -/
public def_wanted circularityOfConvexPartition
    (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (pieces : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hNonempty : pieces.Nonempty)
    (hQ : 0 < volume Q)
    (hPieces : ∀ P ∈ pieces, IsConvexPolygon P ∧ IsClosed P ∧ 0 < volume P)
    (hUnion : (⋃ P ∈ pieces, P) = Q)
    (hDisjoint : ∀ P ∈ pieces, ∀ P' ∈ pieces, P ≠ P' →
      Disjoint (interior P) (interior P')) :
    {Γ : ℝ // Γ = pieces.sup' hNonempty (fun P ↦ circumradius P / inradius P)}

end MathlibExt.Geometry.CircularityOfConvexPartitionWanted
