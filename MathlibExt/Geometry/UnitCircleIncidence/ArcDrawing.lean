/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.UnitCircleIncidence.QuarterArc
public import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma

/-!
# The quarter-arc drawing of points and unit circles

Fix finite sets `S` of points and `Q` of centres in `ℝ × ℝ` and a quadrant `k`. On each `k`-th
quarter arc of a unit circle centred in `Q`, join the points of `S` that are consecutive in the
order of their abscissae. The resulting simple graph `arcGraph S Q k` on `S` has a drawing by these
arcs in which each edge is the graph of a continuous function, the two edges at every crossing are
disjoint, and there are at most `|Q| ^ 2` crossings, because same-quadrant quarter arcs of two
distinct unit circles meet at most once. Summed over the four quadrants, the graphs have at least
half as many edges as there are incidences between `S` and the circles, up to `4 * |Q|`.

## Main definitions

* `UnitCircleIncidence.IsQuarterStep S Q k a b`: `a` and `b` are consecutive points of `S` on a
  `k`-th quarter arc of a unit circle centred in `Q`, with `a` to the left of `b`.
* `UnitCircleIncidence.arcGraph S Q k`: the graph on `S` of these consecutive pairs.

## Main results

* `UnitCircleIncidence.exists_quarterArcDrawing`
* `UnitCircleIncidence.incidences_le_arcEdges`
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set Function MathlibExt.Geometry.SzemerediTrotter

variable (S Q : Finset (ℝ × ℝ)) (k : Fin 4)

/-- **Consecutive points on a quarter arc.** The points `a` and `b` lie on the `k`-th quarter arc of
the unit circle centred at some `c ∈ Q`, `a.1 < b.1`, and no point of `S` on that quarter arc has
abscissa strictly between `a.1` and `b.1`. -/
def IsQuarterStep (a b : ℝ × ℝ) : Prop :=
  ∃ c ∈ Q, InQuarter k c a ∧ InQuarter k c b ∧ a.1 < b.1 ∧
    ∀ r ∈ S, InQuarter k c r → ¬ (a.1 < r.1 ∧ r.1 < b.1)

/-- **Quarter-arc graph.** The simple graph on the points of `S` in which two points are adjacent
when they are consecutive (`IsQuarterStep`) on a `k`-th quarter arc of a unit circle centred in
`Q`. -/
def arcGraph : SimpleGraph S :=
  SimpleGraph.fromRel fun a b => IsQuarterStep S Q k (a : ℝ × ℝ) (b : ℝ × ℝ)

/-- **The quarter-arc drawing.** The graph `arcGraph S Q k` has a drawing that places each point at
itself, draws each edge as the graph of a continuous function over the interval between the
abscissae of its endpoints, has vertex-disjoint edges at every crossing, and has at most `|Q| ^ 2`
crossings. -/
theorem exists_quarterArcDrawing :
    ∃ D : GraphDrawing (arcGraph S Q k),
      (∀ v, D.vertexMap v = (v : ℝ × ℝ)) ∧
      (∀ u v : S, ∀ h : (arcGraph S Q k).Adj u v, (D.vertexMap u).1 < (D.vertexMap v).1 →
        ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
          range (D.edgeArc h).toFun =
            (fun x => (x, φ x)) '' Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
      (∀ x ∈ D.crossings, Disjoint (CrossingDeletion.firstEdge x).toFinset
        (CrossingDeletion.secondEdge x).toFinset) ∧
      D.numCrossings ≤ Q.card ^ 2 := by
  sorry

open Classical in
/-- **Incidences against arc edges.** The number of pairs `(p, c) ∈ S × Q` with `p` on the unit
circle centred at `c` is at most `4 * |Q|` plus twice the total number of edges of the four
quarter-arc graphs. -/
theorem incidences_le_arcEdges :
    ((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1).card ≤
      4 * Q.card + 2 * ∑ k : Fin 4, (arcGraph S Q k).edgeFinset.card := by
  sorry

end MathlibExt.Geometry.UnitCircleIncidence
