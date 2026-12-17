/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Geometry.PlatonicClassificationDefs

/-!
# Compensating edge–face pairs of a convex polyhedron

An edge–face incidence of a convex polytope in `ℝ³` is a facet together with one of its edges and
the unit tangent of that edge along the clockwise traversal of the facet seen from outside. Two
incidences compensate when their edges are parallel, their facets are equal or parallel, and their
tangents are opposite. Hasan and Lubiw show that a convex polyhedron is equiprojective exactly
when its incidences split into compensating pairs.

## Main definitions

* `EdgeFaceIncidence`, `Compensates`: edge–face incidences and compensation.
* `IsPartitionIntoCompensatingPairs`: a set of blocks partitions the incidences into compensating
  pairs, for any convex polytope in `ℝ³`.
* `partition_into_compensating_pairs`: that property, for a full-dimensional polytope.

## Implementation notes

The partition property does not use full-dimensionality, so `IsPartitionIntoCompensatingPairs`
states it for every convex polytope in `ℝ³`, and `partition_into_compensating_pairs`, whose
statement takes a full-dimensional polytope, is that property. A polytope that is not
full-dimensional has no incidences: in dimension 2 an edge in a facet is that facet, so the two
vertex averages agree while a unit normal of the plane is an outward unit normal of the facet, and
in lower dimensions no edge lies in a facet. For such a polytope the empty set of blocks is the only
partition.

## References

* [M. Hasan and A. Lubiw, *Equiprojective polyhedra* (§2)][hasan2003equiprojective]
-/

@[expose] public section

namespace MathlibExt.Geometry.CompensatingEdgeFacePairsWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

open scoped InnerProductSpace

def IsFacet (P : ConvexPolytope 3) (f : Set (E 3)) : Prop :=
  P.IsFace f ∧ ConvexPolytope.faceDim f + 1 = P.dim

def IsPolyEdge (P : ConvexPolytope 3) (e : Set (E 3)) : Prop :=
  P.IsFace e ∧ ConvexPolytope.faceDim e = 1

noncomputable def vertexAverage (P : ConvexPolytope 3) (s : Set (E 3)) : E 3 := by
  classical
  exact ((P.vertices.filter (· ∈ s)).card : ℝ)⁻¹ •
    ∑ v ∈ P.vertices.filter (· ∈ s), v

def IsOutwardNormal (P : ConvexPolytope 3) (f : Set (E 3)) (n : E 3) : Prop :=
  ‖n‖ = 1 ∧ (∀ w ∈ vectorSpan ℝ f, ⟪n, w⟫_ℝ = 0) ∧
    ∀ x ∈ P.toSet, ∀ y ∈ f, ⟪n, x - y⟫_ℝ ≤ 0

def IsClockwiseTangent (P : ConvexPolytope 3) (e f : Set (E 3)) (v : E 3) : Prop :=
  ‖v‖ = 1 ∧ v ∈ vectorSpan ℝ e ∧
    ∀ n : E 3, IsOutwardNormal P f n →
      ⟪WithLp.toLp 2 (crossProduct v (vertexAverage P f - vertexAverage P e)), n⟫_ℝ < 0

structure EdgeFaceIncidence (P : ConvexPolytope 3) where
  edge : Set (E 3)
  facet : Set (E 3)
  facet_isFacet : IsFacet P facet
  edge_isEdge : IsPolyEdge P edge
  edge_sub_facet : edge ⊆ facet
  tangent : E 3
  tangent_isClockwise : IsClockwiseTangent P edge facet tangent

def Compensates (P : ConvexPolytope 3)
    (i j : EdgeFaceIncidence P) : Prop :=
  i ≠ j ∧ vectorSpan ℝ i.edge = vectorSpan ℝ j.edge ∧
    (i.facet = j.facet ∨ vectorSpan ℝ i.facet = vectorSpan ℝ j.facet) ∧
    i.tangent = -j.tangent

-- These declarations move unchanged from `main`, without docstrings; the docstrings of
-- `IsPartitionIntoCompensatingPairs` and `partition_into_compensating_pairs` describe them.
attribute [nolint docBlame] IsFacet IsPolyEdge vertexAverage IsOutwardNormal IsClockwiseTangent
  EdgeFaceIncidence EdgeFaceIncidence.edge EdgeFaceIncidence.facet EdgeFaceIncidence.tangent
  Compensates

/-- **Partition of the edge–face incidences into compensating pairs.** Let $P \subset \mathbb{R}^3$
be a convex polytope, not necessarily full-dimensional. An edge–face incidence of $P$ is a pair
$(e, f)$ of a facet $f$ of $P$ (a face whose affine dimension is one less than that of $P$) and an
edge $e$ of $P$ (a face of affine dimension $1$) contained in $f$, together with a unit vector
$v(e, f)$ parallel to $e$ such that $(v(e, f) \times (c - m)) \cdot n < 0$ for every outward unit
normal $n$ of $f$. Here $c$ and $m$ are the averages of the vertices of $P$ lying in $f$ and in
$e$, and an outward unit normal of $f$ is a unit vector $n$ orthogonal to $f$ with
$(x - y) \cdot n \le 0$ for all $x \in P$ and $y \in f$. For full-dimensional $P$ this condition
picks the tangent of $e$ along the clockwise traversal of the boundary of $f$ seen from outside
$P$. Two distinct incidences $(e, f)$ and $(e', f')$ compensate when $e$ and $e'$ are parallel,
$f$ and $f'$ are equal or have parallel planes, and $v(e, f) = -v(e', f')$. A set $S$ of sets of
incidences partitions the incidences into compensating pairs when every member of $S$ consists of
two distinct incidences that compensate each other, every incidence lies in some member of $S$, and
two members of $S$ that share an incidence are equal.

Source: derived here, for the partition into compensating pairs of [M. Hasan and A. Lubiw,
*Equiprojective polyhedra* (§2)][hasan2003equiprojective], which considers convex polyhedra in
$\mathbb{R}^3$. -/
def IsPartitionIntoCompensatingPairs (P : ConvexPolytope 3)
    (S : Set (Set (EdgeFaceIncidence P))) : Prop :=
  (∀ B ∈ S, ∃ i j, i ≠ j ∧ B = {i, j} ∧ Compensates P i j) ∧
    (∀ i, ∃ B ∈ S, i ∈ B) ∧
    ∀ B₁ ∈ S, ∀ B₂ ∈ S, ∀ i, i ∈ B₁ → i ∈ B₂ → B₁ = B₂

-- `IsPartitionIntoCompensatingPairs` needs no full-dimensionality; the page's statement fixes it,
-- and keeps the name `hP` of the unused hypothesis and the underscores of the name.
set_option linter.unusedVariables false in
/-- **Partition into compensating pairs.** Let $P \subset \mathbb{R}^3$ be a full-dimensional
convex polytope. An edge–face incidence of $P$ is a pair $(e, f)$ in which $f$ is a facet of
$P$ (a face of affine dimension $2$) and $e$ is an edge of $f$ (a face of $P$ of affine
dimension $1$ contained in $f$); each incidence carries its oriented unit tangent $v(e,f) \in
\mathbb{R}^3$, the unit vector parallel to $e$ pointing along the clockwise traversal of the
boundary of $f$ viewed from outside $P$. Two distinct incidences $(e,f)$ and $(e',f')$
compensate when their edges are parallel, their facets are equal or have parallel planes, and
$v(e,f) = -v(e',f')$. For a set $S$ of sets of edge–face incidences of $P$, the requested value
consists of a proposition and a proof that it holds exactly when every block of $S$ consists of two
distinct compensating incidences and every incidence belongs to exactly one block of $S$. This is a
property of the given $S$; it does not assert that such an $S$ exists for every $P$.

The clockwise convention is pinned down by the facet vertex centroid and the edge vertex
midpoint: with $c$ the average of the vertices of $P$ lying in $f$ and $m$ the average of the
vertices of $P$ lying in $e$, $v$ is clockwise when $(v \times (c - m)) \cdot n < 0$ for every
outward unit normal $n$ of $f$.

Source: M. Hasan and A. Lubiw, *Equiprojective polyhedra*, Computational Geometry 40 (2008),
148–155 (https://doi.org/10.1016/j.comgeo.2007.05.002); also the authors' CCCG 2003 version,
pp. 47–50, §2, definition of edge–face duples, parallelism and compensation. -/
@[nolint unusedArguments defsWithUnderscore]
def partition_into_compensating_pairs (P : ConvexPolytope 3)
    (hP : P.IsFullDim) (S : Set (Set (EdgeFaceIncidence P))) :
    { isPartition : Prop // isPartition ↔
      (∀ B ∈ S, ∃ i j, i ≠ j ∧ B = {i, j} ∧ Compensates P i j) ∧
      (∀ i, ∃ B ∈ S, i ∈ B) ∧
      ∀ B₁ ∈ S, ∀ B₂ ∈ S, ∀ i, i ∈ B₁ → i ∈ B₂ → B₁ = B₂ } :=
  ⟨IsPartitionIntoCompensatingPairs P S, Iff.rfl⟩

end MathlibExt.Geometry.CompensatingEdgeFacePairsWanted
