/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.DCEL

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.DoublyConnectedEdgeList

/-- **Doubly-connected edge list of a plane straight-line graph.** For a finite set `S` of
segments in the plane, each given by its two endpoints, such that every segment has positive
length and any two distinct segments meet at most in common endpoints, table sizes and a
doubly-connected edge list over `ℝ` that is valid (`DoublyConnectedEdgeList.IsValid`) and whose
edge segments are exactly the segments of `S`: the set of segments of its half-edges equals the
set of segments of `S`, so no input segment is merged with another or subdivided. The set may be
empty, and the graph need not be connected.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 10, “Doubly-connected Edge List”,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
Utrecht University, *Geometric Algorithms*, 2023, “Subdivision representation and map overlay”,
slides 11 and 24, https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides2b.pdf. -/
def_wanted ofSegments (S : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (hpos : ∀ s ∈ S, s.1 ≠ s.2)
    (hmeet : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆ ({s.1, s.2} : Set (ℝ × ℝ)) ∩ {t.1, t.2}) :
    Σ n : ℕ × ℕ × ℕ, {r : DoublyConnectedEdgeList ℝ n.1 n.2.1 n.2.2 //
      r.IsValid ∧ Set.range r.edgeSegment = {t | ∃ s ∈ S, t = segment ℝ s.1 s.2}}

end Cslib.Algorithms.Lean.Geometry.DoublyConnectedEdgeList
