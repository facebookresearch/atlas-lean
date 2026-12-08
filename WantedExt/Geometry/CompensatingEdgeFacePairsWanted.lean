/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.PlatonicClassificationWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Geometry.CompensatingEdgeFacePairsWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

open scoped InnerProductSpace

def IsFacet (P : ConvexPolytope 3) (f : Set (E 3)) : Prop :=
  P.IsFace f ∧ ConvexPolytope.faceDim f = 2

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

/-- **Partition into compensating pairs.** Let $P \subset \mathbb{R}^3$ be a full-dimensional
convex polytope. An edge–face incidence of $P$ is a pair $(e, f)$ in which $f$ is a facet of
$P$ (a face of affine dimension $2$) and $e$ is an edge of $f$ (a face of $P$ of affine
dimension $1$ contained in $f$); each incidence carries its oriented unit tangent $v(e,f) \in
\mathbb{R}^3$, the unit vector parallel to $e$ pointing along the clockwise traversal of the
boundary of $f$ viewed from outside $P$. Two distinct incidences $(e,f)$ and $(e',f')$
compensate when their edges are parallel, their facets are equal or have parallel planes, and
$v(e,f) = -v(e',f')$. For a set $S$ of sets of edge–face incidences of $P$,
`partition_into_compensating_pairs P hP S` is the proposition that $S$ is a partition of the
set of incidences of $P$ into two-element blocks whose members compensate: each block of $S$
is a pair of distinct compensating incidences, and every incidence lies in exactly one block
of $S$. This is a property of the given $S$; it does not assert that such an $S$ exists for
every $P$.

The clockwise convention is pinned down by the facet vertex centroid and the edge vertex
midpoint: with $c$ the average of the vertices of $P$ lying in $f$ and $m$ the average of the
vertices of $P$ lying in $e$, $v$ is clockwise when $(v \times (c - m)) \cdot n < 0$ for every
outward unit normal $n$ of $f$.

Source: M. Hasan and A. Lubiw, *Equiprojective polyhedra*, Computational Geometry 40 (2008),
148–155 (https://doi.org/10.1016/j.comgeo.2007.05.002); also the authors' CCCG 2003 version,
pp. 47–50, §2, definition of edge–face duples, parallelism and compensation. -/
def_wanted partition_into_compensating_pairs (P : ConvexPolytope 3)
    (hP : P.IsFullDim) (S : Set (Set (EdgeFaceIncidence P))) :
    { isPartition : Prop // isPartition ↔
      (∀ B ∈ S, ∃ i j, i ≠ j ∧ B = {i, j} ∧ Compensates P i j) ∧
      (∀ i, ∃ B ∈ S, i ∈ B) ∧
      ∀ B₁ ∈ S, ∀ B₂ ∈ S, ∀ i, i ∈ B₁ → i ∈ B₂ → B₁ = B₂ }

end MathlibExt.Geometry.CompensatingEdgeFacePairsWanted
