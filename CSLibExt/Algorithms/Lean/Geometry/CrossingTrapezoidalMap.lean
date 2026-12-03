/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions.SumProd

/-!
# Vertical decomposition of crossing segments

Unlike `TrapezoidalMapInput`, the segments here may cross in their interiors or touch the
bounding square. Vertical walls start both at endpoints and at intersections. Within the square,
a point at the same abscissa is on the extension if no input segment or box edge lies strictly
between it and the launch point. This includes the first hit but not points beyond it.

## References

* ETH Zürich, *Computational Geometry*, autumn 2013, Chapter 10, Definition 10.1, p. 100.
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

open Set

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt
local notation "seg[" s "]" => segment ℝ (s : Seg).1 s.2

/-- **Events of a segment arrangement.** These are the endpoints of input segments and all
points at which two distinct input segments meet. A shared endpoint is just one event. -/
def events (S : Finset Seg) : Set Pt :=
  {p | (∃ s ∈ S, p = s.1 ∨ p = s.2) ∨
    ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ p ∈ seg[s] ∧ p ∈ seg[t]}

/-- **General position in the closed unit square.** Segments are oriented left to right.
Distinct segments meet in at most one point, either a common endpoint or a point interior to
both, no three contain the same point, and distinct events have distinct abscissas. -/
structure InGeneralPosition (S : Finset Seg) : Prop where
  ordered : ∀ s ∈ S, s.1.1 < s.2.1
  inside : ∀ s ∈ S, seg[s] ⊆ Icc 0 1 ×ˢ Icc 0 1
  uniqueMeet : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (seg[s] ∩ seg[t]).Subsingleton
  meetKind : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ p ∈ seg[s] ∩ seg[t],
    ((p = s.1 ∨ p = s.2) ∧ (p = t.1 ∨ p = t.2)) ∨
    (s.1.1 < p.1 ∧ p.1 < s.2.1 ∧ t.1.1 < p.1 ∧ p.1 < t.2.1)
  noTriple : ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ S, s ≠ t → s ≠ u → t ≠ u →
    seg[s] ∩ seg[t] ∩ seg[u] = ∅
  distinctX : (events S).InjOn Prod.fst

/-- **Vertical extensions of one event.** A point is visible straight up or down from the
launch point until the first hit. The hit itself is included. The sides of the box are
features too: an extension along a vertical box side has length zero. -/
def verticalExtension (S : Finset Seg) (e : Pt) : Set Pt :=
  {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | e.1 = p.1 ∧
    ¬ ∃ y ∈ Ioo (min e.2 p.2) (max e.2 p.2),
      p.1 = 0 ∨ p.1 = 1 ∨ y = 0 ∨ y = 1 ∨ ∃ s ∈ S, (p.1, y) ∈ seg[s]}

/-- **Vertical walls of an arrangement.** The union of the two closed extensions from each
event, including proper crossings and shared endpoints. -/
def walls (S : Finset Seg) : Set Pt := ⋃ e ∈ events S, verticalExtension S e

/-- Every event launches a wall, even when it is already on the boundary. -/
theorem mem_walls_of_event {S : Finset Seg} {e : Pt} (he : e ∈ events S)
    (hbox : e ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : e ∈ walls S := by
  unfold walls
  refine mem_iUnion₂.mpr ⟨e, he, ?_⟩
  refine ⟨hbox, rfl, ?_⟩
  simp

/-- **Input strokes.** The union of the given closed line segments. -/
def strokes (S : Finset Seg) : Set Pt := ⋃ s ∈ S, seg[s]

/-- **Open region cut by the construction.** Removing the closed walls and the input strokes
from the interior of the square leaves exactly the union of the open faces. -/
def freeRegion (S : Finset Seg) : Set Pt :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) \ (strokes S ∪ walls S)

/-- **Cells of a planar subdivision.** Vertices are points; edges and faces are their
relatively open point sets, without their bounding vertices or edges. -/
structure Cells where
  vertices : Set Pt
  edges : Set (Set Pt)
  faces : Set (Set Pt)

/-- **Trapezoidal map of possibly crossing segments.** Draw the input segments, the boundary
of the unit square, and the vertical extensions of all events. The vertices are the corners,
events and wall hits. The open edges are the components of the drawn lines minus the vertices;
the open faces are the components of the free region. For inputs in general position the
faces are trapezoids, with triangular faces allowed (ETH Zürich, Definition 10.1). -/
def trapezoidalMap (S : Finset Seg) : Cells :=
  let box : Set Pt := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let boundary := box \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  let corners : Set Pt := ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)
  let hits := {p ∈ walls S | p ∈ strokes S ∨ p.2 = 0 ∨ p.2 = 1}
  let vertices := corners ∪ events S ∪ hits
  let openEdges := (boundary ∪ strokes S ∪ walls S) \ vertices
  ⟨vertices, {E | ∃ p ∈ openEdges, connectedComponentIn openEdges p = E},
    {F | ∃ p ∈ freeRegion S, connectedComponentIn (freeRegion S) p = F}⟩

/-- **Four supporting sides of a face.** Over an open horizontal interval the face lies
between two input segments or horizontal sides of the square. Both supports span the closed
interval. Their vertical gaps there are nonnegative and at least one endpoint gap is positive,
so at most one of the two vertical sides can collapse. -/
def HasTrapezoidalBounds (S : Finset Seg) (F : Set Pt) : Prop :=
  let supports : Set Seg := (S : Set Seg) ∪ {((0, 0), (1, 0)), ((0, 1), (1, 1))}
  ∃ b ∈ supports, ∃ t ∈ supports, ∃ l r : ℝ, ∃ low high : ℝ → ℝ, l < r ∧
    (∀ x ∈ Icc l r, (x, low x) ∈ seg[b] ∧ (x, high x) ∈ seg[t] ∧ low x ≤ high x) ∧
    (low l < high l ∨ low r < high r) ∧
    F = {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (low p.1) (high p.1)}

end Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
