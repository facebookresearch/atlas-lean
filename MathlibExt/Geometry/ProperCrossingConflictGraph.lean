/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Geometry.TwoD

/-!
# Proper-crossing conflict graph of a complete geometric graph

For a finite set `P` of points in the Euclidean plane with no three collinear, the proper-crossing
conflict graph has one vertex for each segment between two distinct points of `P`, and joins two
distinct segments exactly when their open segments meet.

## Main definitions

* `properCrossingConflictGraph P hP`: the proper-crossing conflict graph of `P`, with the
  characterisation of its adjacency relation.

## Implementation notes

The declaration keeps the namespace of the module it was stated in, so its name does not change.
Its graph takes its adjacency relation to be the stated characterisation, which is symmetric and
irreflexive; the characterisation then holds by definition. The construction does not use the
hypothesis that no three points of `P` are collinear, which the statement keeps.
-/

@[expose] public section

namespace MathlibExt.Geometry.ProperCrossingConflictGraphWanted

/-- **Proper-crossing conflict graph of a complete geometric graph.** Let $P$ be a finite set of
points in the Euclidean plane with no three collinear (`EuclideanGeometry.NonTrilinear`). The
proper-crossing conflict graph $X(P)$ is the simple graph whose vertices are the closed segments
between unordered pairs of distinct points of $P$ (represented as `Sym2`: $v = \{a, b\}$ with
$a, b \in P$ and $a \ne b$), and in which distinct vertices $v = \{a, b\}$ and $w = \{c, d\}$
are adjacent exactly when the open segments $(a, b)$ and $(c, d)$ are not disjoint
(`¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d)`), i.e. they meet in a point interior to
both segments. In particular, two segments sharing only an endpoint are not adjacent, since
endpoints lie outside `openSegment`.

Sources: The Open Problems Project, problem 75 (https://topp.openproblem.net/p75), the coloring
condition and its plane-subgraph formulation; T. Antić, M. Balko, and B. Vogtenhuber, Crossing and
Non-Crossing Families, GD 2025, §1 and §1.1 (https://doi.org/10.4230/LIPIcs.GD.2025.19), crossing
families and plane subgraphs of complete geometric graphs. -/
public def properCrossingConflictGraph
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : EuclideanGeometry.NonTrilinear (↑P : Set (EuclideanSpace ℝ (Fin 2)))) :
    { G : SimpleGraph { e : Sym2 (EuclideanSpace ℝ (Fin 2)) //
        ∃ a b, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ e = Sym2.mk a b } //
      ∀ v w : { e : Sym2 (EuclideanSpace ℝ (Fin 2)) //
        ∃ a b, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ e = Sym2.mk a b },
        G.Adj v w ↔
          v.val ≠ w.val ∧
            ∃ a b c d,
              a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧
                v.val = Sym2.mk a b ∧ w.val = Sym2.mk c d ∧
                  ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d) } :=
  ⟨{ Adj := fun v w =>
        v.val ≠ w.val ∧
          ∃ a b c d,
            a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧
              v.val = Sym2.mk a b ∧ w.val = Sym2.mk c d ∧
                ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d)
     symm := ⟨fun _ _ ⟨hne, a, b, c, d, ha, hb, hc, hd, hv, hw, hdis⟩ =>
       ⟨hne.symm, c, d, a, b, hc, hd, ha, hb, hw, hv, fun h => hdis h.symm⟩⟩
     loopless := ⟨fun _ h => h.1 rfl⟩ },
    fun _ _ => by
      have _ := hP
      exact Iff.rfl⟩

end MathlibExt.Geometry.ProperCrossingConflictGraphWanted
