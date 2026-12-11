/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.AlgebraicGeometry.LineArrangement

/-!
# Cells of a real projective line arrangement

For a finite arrangement of at least two distinct lines in the real projective plane, the
vertices are the singular points, the edges are the connected components of its individual
lines with the vertices removed, and the faces are the connected components of the complement
of all its lines. The topology is the quotient topology on real projective space. A triangular
face has exactly three distinct arrangement edges in its boundary. An arrangement is trivial
if the lines are concurrent.

## References

* S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1 (p. 69) for the
  terminology and §5.2 (p. 73, Proposition 5.3 and the following counts) for the real projective
  arrangement and its face sizes.
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace LineArrangement

/-- **Points of a real projective line.** The line with homogeneous coefficient vector `ℓ`
is the set of projective points orthogonal to `ℓ`.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 71,
for orthogonality in the antipodal sphere model. Here incidence is expressed in homogeneous
coordinates by `Projectivization.orthogonal`. -/
def linePoints (ℓ : ℙ ℝ (Fin 3 → ℝ)) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | p.orthogonal ℓ}

variable (A : LineArrangement ℝ)

/-- **Carrier of a real projective line arrangement.** The union of the lines of the
arrangement, represented as the set of projective points belonging to at least one line.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 69,
for removing all arrangement lines to form the cells. The union is named here to express
that complement. -/
def carrier : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ ℓ ∈ A.lines, p ∈ linePoints ℓ}

/-- **Vertices of a real projective line arrangement.** The vertices are the singular points,
namely the points on at least two distinct arrangement lines.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 69,
and the counts by vertex multiplicity in §5.2, p. 73. -/
noncomputable def vertices : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  ↑A.singularPoints

/-- **Edges of a real projective line arrangement.** The edges are the connected components
of its individual lines after removing the vertices. The point specifying a component belongs
to the punctured line, so the empty set is not an edge.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 69,
for maximal vertex-free pieces of lines and §5.2, p. 73, for projective arrangements.
Here each component is specified by one of its points. -/
def edges : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  {e | ∃ ℓ ∈ A.lines, ∃ p ∈ linePoints ℓ \ A.vertices,
    e = connectedComponentIn (linePoints ℓ \ A.vertices) p}

/-- **Faces of a real projective line arrangement.** The faces are the connected components
of the complement of the union of the lines. Only nonempty components are included.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 69,
for connected pieces of the complement and §5.2, p. 73, for projective faces.
Here each component is specified by one of its points. -/
def faces : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  {f | ∃ p ∈ A.carrierᶜ, f = connectedComponentIn A.carrierᶜ p}

/-- **Boundary edges in a real projective line arrangement.** The arrangement edges lying
entirely in the topological boundary of `f`. Contact only at an endpoint does not count.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.2, p. 73,
for faces surrounded by a given number of edges. Here an edge on the boundary is encoded
by inclusion in the topological frontier. -/
def boundaryEdges (f : Set (ℙ ℝ (Fin 3 → ℝ))) : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  {e ∈ A.edges | e ⊆ frontier f}

/-- **Triangular face of a real projective line arrangement.** A face whose boundary contains
exactly three distinct arrangement edges.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.2, p. 73,
the `k`-faces in the definition of the counts `p_k`, with `k = 3`. Here the count is the
cardinality of the set of edges included in the topological frontier. -/
def IsTriangularFace (f : Set (ℙ ℝ (Fin 3 → ℝ))) : Prop :=
  f ∈ A.faces ∧ (A.boundaryEdges f).encard = 3

/-- **Trivial real projective line arrangement.** A real projective line arrangement is
trivial if a common point lies on all of its lines.

Source: S. Felsner, *Geometric Graphs and Arrangements*, Vieweg (2004), §5.1, p. 69,
for the definition by concurrence. -/
def IsTrivial : Prop :=
  ∃ p, ∀ ℓ ∈ A.lines, p ∈ linePoints ℓ

end LineArrangement
