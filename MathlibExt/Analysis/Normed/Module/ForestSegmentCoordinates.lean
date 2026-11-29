/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`openai/math` at revision `3344da59991ed94f9ba711217b29c1d760badfa6`.

* `lean/OAI/Analysis/ForestSpace/Polar.lean`: the closed coordinate-span
  construction (`coordinateSubspace`).

Licensed under the Apache License, Version 2.0; see `lean/LICENSE` at that revision.
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
The cited file and accompanying notices name no copyright holder or individual authors.
-/

module

public import MathlibExt.Analysis.Normed.Module.SegmentNorm

/-!
# Coordinate space of a segment-norm completion

For any partially ordered type `V`, take the closed span of the extended coordinate
functionals in the real continuous dual of the disjoint-segment norm completion on `V`.
The span has the inherited operator norm; we do not identify it with the full dual.

## References

* OpenAI, *math*, `lean/OAI/Analysis/ForestSpace/Polar.lean`, lines 172–207
  (`eStar`, `coordinateSubspace`, and `X`):
  <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Polar.lean#L172-L207>.
-/

public section

open UniformSpace

namespace MathlibExt.Analysis.ForestSegmentSpace

/-- **Coordinate space of a segment-norm completion.** For a partially ordered type `V`,
let `J` be the completion of the finitely supported real vectors in the disjoint-segment norm.
The norm is the square root of the supremum of the sums of squared segment sums over all finite
indexed families of pairwise disjoint, finite order-convex chains, allowing empty segments and
an empty family. This submodule of the real continuous dual of `J` is the operator-norm-closed
real span of the extensions of coordinate evaluation to `J`, with the inherited operator norm.

See OpenAI, *math*, `lean/OAI/Analysis/ForestSpace/Polar.lean`, lines 172–207. -/
noncomputable def segmentCoordinateSpace (V : Type*) [PartialOrder V] :
    Submodule ℝ (StrongDual ℝ (Completion (SegmentVector V))) :=
  (Submodule.span ℝ (Set.range (SegmentVector.coordinate (V := V)))).topologicalClosure

variable {V : Type*} [PartialOrder V]

/-- **Closedness of the coordinate space.** The coordinate space of a partially ordered type
is closed in the operator norm of the continuous dual of its segment-norm completion. -/
theorem isClosed_segmentCoordinateSpace :
    IsClosed (segmentCoordinateSpace V : Set (StrongDual ℝ (Completion (SegmentVector V)))) :=
  Submodule.isClosed_topologicalClosure _

/-- **Coordinate membership.** Each extended coordinate evaluation belongs to the coordinate
space of the partial order. -/
theorem coordinate_mem_segmentCoordinateSpace (v : V) :
    SegmentVector.coordinate v ∈ segmentCoordinateSpace V :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self v))

/-- **Minimality of the coordinate space.** A closed real submodule of the continuous dual of
the segment-norm completion contains the coordinate space exactly when it contains every extended
coordinate evaluation. -/
theorem segmentCoordinateSpace_le_iff
    {Y : Submodule ℝ (StrongDual ℝ (Completion (SegmentVector V)))}
    (hY : IsClosed (Y : Set (StrongDual ℝ (Completion (SegmentVector V))))) :
    segmentCoordinateSpace V ≤ Y ↔ ∀ v : V, SegmentVector.coordinate v ∈ Y := by
  refine ⟨fun h v => h (coordinate_mem_segmentCoordinateSpace v), fun h => ?_⟩
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (Set.forall_mem_range.mpr h)) hY

end MathlibExt.Analysis.ForestSegmentSpace
