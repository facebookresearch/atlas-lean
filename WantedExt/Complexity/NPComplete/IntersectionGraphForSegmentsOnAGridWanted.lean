/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INTERSECTION GRAPH FOR SEGMENTS ON A GRID is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND46] INTERSECTION GRAPH FOR SEGMENTS ON A
GRID, p. 219, crediting F. Gavril, "Some NP-complete problems on graphs", Proceedings of the
11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore (1977),
91-95 (transformation from 3-PARTITION).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid

/-!
# INTERSECTION GRAPH FOR SEGMENTS ON A GRID is NP-complete

INSTANCE: a graph `G = (V, E)` and positive integers `M`, `N`.
QUESTION: is `G` the intersection graph for a set of line segments on an `M × N` grid, i.e. is
there a one-to-one function `f` that maps each `v ∈ V` to a line segment
`f(v) = [(x, y), (z, w)]`, where `1 ≤ x ≤ z ≤ M`, `1 ≤ y ≤ w ≤ N`, and either `x = z` or
`y = w`, such that `{u, v} ∈ E` if and only if the line segments `f(u)` and `f(v)` intersect?

A segment `[(x, y), (z, w)]` is MathlibExt's closed straight-line segment
`SimpleGraph.Segment (x, y) (z, w)` in `ℝ × ℝ` (a single point when `x = z` and `y = w`), and
two segments intersect when they share a point. The "if and only if" is required for distinct
vertices `u ≠ v` (a segment always meets itself, while the graph has no loops).

Membership in NP with the vertex count `n` in binary: only the vertices incident to an edge
(at most `2|E|`) need segments in a certificate. An isolated vertex can always take a single
grid point covered by no other segment (a point meets only segments through it), and in any
representation each isolated vertex's segment has an endpoint on no other segment, distinct for
distinct isolated vertices. So the instance is a yes-instance iff some placement of the
non-isolated vertices leaves at least as many uncovered points of the `M × N` grid as there are
isolated vertices, and that count is computed in polynomial time from the at most `2|E|` axis-
parallel segments (merge overlapping segments per line, then subtract crossings).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: vertex count `n` (vertices `0, …, n - 1`), edge list, `M`, `N`. -/
abbrev IntersectionGraphForSegmentsOnAGridInstance := ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : IntersectionGraphForSegmentsOnAGridInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `M`, `N` are
positive. -/
def WellFormed (i : IntersectionGraphForSegmentsOnAGridInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2.1 ∧ 0 < i.2.2.2

/-- A grid segment `[(x, y), (z, w)]`, given by its endpoints `((x, y), (z, w))`. -/
abbrev GridSegment := (ℕ × ℕ) × (ℕ × ℕ)

/-- `[(x, y), (z, w)]` lies on the `M × N` grid: `1 ≤ x ≤ z ≤ M`, `1 ≤ y ≤ w ≤ N`, and it is
vertical (`x = z`) or horizontal (`y = w`). -/
def OnGrid (M N : ℕ) (σ : GridSegment) : Prop :=
  1 ≤ σ.1.1 ∧ σ.1.1 ≤ σ.2.1 ∧ σ.2.1 ≤ M ∧ 1 ≤ σ.1.2 ∧ σ.1.2 ≤ σ.2.2 ∧ σ.2.2 ≤ N ∧
    (σ.1.1 = σ.2.1 ∨ σ.1.2 = σ.2.2)

/-- The points of the segment `[(x, y), (z, w)]` in the real plane. -/
def segPoints (σ : GridSegment) : Set (ℝ × ℝ) :=
  SimpleGraph.Segment ((σ.1.1 : ℝ), (σ.1.2 : ℝ)) ((σ.2.1 : ℝ), (σ.2.2 : ℝ))

/-- `G` is the intersection graph of a one-to-one assignment of grid segments on the `M × N`
grid to its vertices. -/
def IntersectionGraphForSegmentsOnAGridFeasible
    (i : IntersectionGraphForSegmentsOnAGridInstance) : Prop :=
  ∃ f : Fin i.1 → GridSegment, Function.Injective f ∧ (∀ v, OnGrid i.2.2.1 i.2.2.2 (f v)) ∧
    ∀ u v, u ≠ v → ((Graph i).Adj u v ↔ (segPoints (f u) ∩ segPoints (f v)).Nonempty)

open Classical in
/-- INTERSECTION GRAPH FOR SEGMENTS ON A GRID as a decision problem over bitstrings. -/
noncomputable def intersectionGraphForSegmentsOnAGridDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntersectionGraphForSegmentsOnAGridInstance) x with
  | some i => decide (WellFormed i ∧ IntersectionGraphForSegmentsOnAGridFeasible i)
  | none => false

/-- **INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted intersectionGraphForSegmentsOnAGrid_mem_NP :
    intersectionGraphForSegmentsOnAGridDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to INTERSECTION GRAPH FOR SEGMENTS ON A GRID.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND46]; Gavril (1977). -/
public theorem_wanted satDec_polyManyOneRed_intersectionGraphForSegmentsOnAGrid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intersectionGraphForSegmentsOnAGridDec

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
