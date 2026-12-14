/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The unit two-sphere

The unit two-sphere in three-dimensional Euclidean space, as a manifold, used by the statement on
regular octahedra inscribed in smoothly embedded spheres
(`WantedExt/Geometry/InscribedRegularOctahedronWanted.lean`). It keeps the namespace of that
module.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

namespace MathlibExt.Geometry.InscribedRegularOctahedronWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-3385-015`), CC BY 4.0. -/

/-- The unit two-sphere in three-dimensional space, as a manifold
(the subtype `Metric.sphere` in `EuclideanSpace ℝ (Fin 3)`). -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

end MathlibExt.Geometry.InscribedRegularOctahedronWanted
