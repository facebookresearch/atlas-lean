/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.UnitCircleIncidence.ArcDrawing
import MathlibExt.Geometry.UnitCircleIncidence.MonotoneSweep
import MathlibExt.Geometry.SzemerediTrotter.IncidenceCounting

/-!
# An incidence bound for points and unit circles

Székely's crossing-number proof: after a rotation that gives the points distinct abscissae, the
quarter-arc graphs of `UnitCircleIncidence.arcGraph` are drawn by `x`-monotone arcs with at most
`|Q| ^ 2` crossings, so the crossing lemma (`SzemerediTrotter.CrossingDeletion.cubic_bound`, with the
planar bound `UnitCircleIncidence.monotone_edge_bound`) bounds their edges, and the edges bound the
incidences (`UnitCircleIncidence.incidences_le_arcEdges`).

## Main result

* `UnitCircleIncidenceBoundWanted.unit_circle_incidence_bound`

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combinatorics,
  Probability and Computing 6 (1997), 353–358.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidenceBoundWanted

open Classical in
/-- **An incidence bound for points and unit circles.** There is an absolute constant `C > 0`
such that for finite sets `P` of points and `Q` of centers in the Euclidean plane, every set `E`
of incidences between `P` and the radius-one circles centered at `Q` satisfies
`|E| ≤ C * (|P|^(2/3) * |Q|^(2/3) + |P| + |Q|)`. The finite sets encode distinct points and
distinct circles; no general-position or nonemptiness assumption is required. Taking all
incidences gives the full incidence bound, and subsets give every subgraph.

Sources: L. A. Székely, [*Crossing Numbers and Hard Erdős Problems in Discrete Geometry*]
(https://doi.org/10.1017/S0963548397002976), Combinatorics, Probability and Computing 6(3)
(1997), 353–358, Theorems 4 and 8. -/
public theorem unit_circle_incidence_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
        (E : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        E ⊆ ((P.product Q).filter fun pair => dist pair.1 pair.2 = 1) →
        (E.card : ℝ) ≤
          C * ((P.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) +
            (P.card : ℝ) + (Q.card : ℝ)) := by
  sorry

end MathlibExt.Geometry.UnitCircleIncidenceBoundWanted
