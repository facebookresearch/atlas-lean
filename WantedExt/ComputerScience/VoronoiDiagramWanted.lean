/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
public import Mathlib.Analysis.Convex.Topology

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **Cells, edges and vertices of a planar Voronoi diagram, as a statement.**
For `n ≥ 2` distinct sites, the closed cells
are the finite intersections of the other sites' closed bisector half-planes, giving convex
polygonal regions that may be unbounded. There are `n` distinct cells and they cover the plane;
all distance minimizers are retained at ties. Vertices have at least three nearest sites.
The nonempty pair-edges are exactly the connected components of the two-nearest-site locus,
open relative to their perpendicular bisectors. Each is a nondegenerate open segment, an open
ray, or a line; its closure adds precisely its finite endpoints, all of which are vertices.
The embedding expresses distinctness, and no general position assumption is imposed.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 11, pp. 67–69,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure",
*ACM Computing Surveys* 23(3), 1991, p. 347. The cells here are closed; Mount starts with
strict cells and takes closures for the diagram. Polygonality is expressed by the finite
half-plane intersection, without a boundedness requirement. -/
theorem_wanted voronoiDiagram_spec (n : ℕ) (sites : Fin n ↪ Plane) (hn : 2 ≤ n) :
    (∀ (i : Fin n) (q : Plane), q ∈ voronoiDiagram sites hn i ↔
      ∀ j : Fin n, ‖q - sites i‖ ≤ ‖q - sites j‖) ∧
    (∀ i : Fin n, voronoiDiagram sites hn i =
      ⋂ (j : Fin n) (_ : j ≠ i),
        {q : Plane | ⟪sites j - sites i, q⟫ ≤ (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2) / 2}) ∧
    (∀ i j : Fin n, i ≠ j →
      frontier {q : Plane | ⟪sites j - sites i, q⟫ ≤
        (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2) / 2} =
          (AffineSubspace.perpBisector (sites i) (sites j) : Set Plane)) ∧
    (∀ i : Fin n, IsClosed (voronoiDiagram sites hn i) ∧
      Convex ℝ (voronoiDiagram sites hn i) ∧ sites i ∈ voronoiDiagram sites hn i) ∧
    Function.Injective (voronoiDiagram sites hn) ∧
    (⋃ i : Fin n, voronoiDiagram sites hn i) = univ ∧
    (∀ (q : Plane) (i : Fin n), i ∈ voronoiNearestSites sites hn q ↔
      ∀ j : Fin n, dist q (sites i) ≤ dist q (sites j)) ∧
    (∀ q : Plane, q ∈ voronoiVertices sites hn ↔
      3 ≤ (voronoiNearestSites sites hn q).card) ∧
    (∀ (i j : Fin n) (q : Plane), q ∈ voronoiEdge sites hn i j ↔
      i ≠ j ∧ voronoiNearestSites sites hn q = {i, j}) ∧
    (∀ E : Set Plane,
      (∃ i j : Fin n, E = voronoiEdge sites hn i j ∧ E.Nonempty) ↔
        ∃ q : Plane, (voronoiNearestSites sites hn q).card = 2 ∧
          E = connectedComponentIn {x : Plane |
            (voronoiNearestSites sites hn x).card = 2} q) ∧
    (∀ i j : Fin n, i ≠ j →
      IsOpen ((↑) ⁻¹' voronoiEdge sites hn i j :
        Set (AffineSubspace.perpBisector (sites i) (sites j)))) ∧
    (∀ i j : Fin n,
      voronoiClosedEdge sites hn i j = closure (voronoiEdge sites hn i j) ∧
      voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j ⊆
        voronoiVertices sites hn) ∧
    (∀ i j : Fin n, (voronoiEdge sites hn i j).Nonempty →
      (∃ a b : Plane, a ≠ b ∧
        voronoiEdge sites hn i j = openSegment ℝ a b ∧
        voronoiClosedEdge sites hn i j = segment ℝ a b ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = {a, b}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        voronoiEdge sites hn i j = (fun t : ℝ => a + t • v) '' Ioi 0 ∧
        voronoiClosedEdge sites hn i j = (fun t : ℝ => a + t • v) '' Ici 0 ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = {a}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        voronoiEdge sites hn i j = range (fun t : ℝ => a + t • v) ∧
        voronoiClosedEdge sites hn i j = range (fun t : ℝ => a + t • v) ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = ∅))

end Cslib.Algorithms.Lean.Geometry
