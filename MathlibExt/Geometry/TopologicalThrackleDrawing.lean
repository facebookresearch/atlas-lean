/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TopologicalPlaneDrawing

/-! # Topological thrackle drawings -/

@[expose] public section

open Set

namespace MathlibExt.Geometry.TopologicalPlaneDrawing

variable {V : Type*} {G : SimpleGraph V}

/-- **Topological thrackle drawing.** The vertex type is finite, and every pair of distinct
edges meets in exactly one point. The meeting is either their common graph endpoint, with
the two arcs locally forming two distinct rays in a plane chart, or an interior point of
both arcs, with their local traces mapped to the two coordinate axes by a plane chart.
The arcs are continuous and simple, not required to be differentiable.

Source: R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017, abstract and §1,
p. 160, https://doi.org/10.1007/978-3-319-73915-1_14. The rays and axes implement the
non-tangent and proper-crossing conditions with local homeomorphisms. The smooth-arc
convention in The Open Problems Project, Problem 30, is not assumed. -/
def IsTopologicalThrackle (D : TopologicalPlaneDrawing G) : Prop :=
  Finite V ∧ ∀ ⦃e f : G.edgeSet⦄, e ≠ f → ∃ p,
    D.trace e ∩ D.trace f = {p} ∧
      ((D.IsCommonEndpoint e f p ∧ D.HasLocalAxes true e f p) ∨
        (p ∈ D.interiorTrace e ∧ p ∈ D.interiorTrace f ∧ D.HasLocalAxes false e f p))

end MathlibExt.Geometry.TopologicalPlaneDrawing
