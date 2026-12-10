/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SzemerediTrotter.IncidenceCounting

namespace MathlibExt.Geometry.SzemerediTrotter

/-- A list of `m` points has `m - 1` consecutive pairs. -/
example (points : List ℕ) : (points.zip (points.drop 1)).length = points.length - 1 :=
  IncidenceAlgebra.consecutivePairs_length points

/-- A cubic bound on `e` in terms of `p` and `l` becomes a bound by real powers. -/
example {e p l : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : e ^ (3 : ℕ) ≤ p ^ (2 : ℕ) * l ^ (2 : ℕ)) :
    e ≤ p ^ (2 / 3 : ℝ) * l ^ (2 / 3 : ℝ) :=
  IncidenceAlgebra.edge_le_mul_rpow he hp hl h

/-- Three points `0 < 1 < 2` on one line, listed in increasing order. -/
example :
    IncidenceAlgebra.pointsOn (Finset.range 3) (fun (_ : ℕ) (_ : Unit) => True) () = [0, 1, 2] := by
  simp [IncidenceAlgebra.pointsOn, Finset.sort_range, List.range_succ]

/-- The incidence graph of three points on one line joins consecutive points only. -/
example :
    let G := IncidenceAlgebra.incidenceGraph (Finset.range 3) ({()} : Finset Unit)
      (fun (_ : ℕ) (_ : Unit) => True)
    G.Adj 0 1 ∧ G.Adj 1 2 ∧ ¬ G.Adj 0 2 := by
  intro G
  simp [G, IncidenceAlgebra.incidenceGraph, IncidenceAlgebra.unorderedEdges,
    IncidenceAlgebra.orderedEdges, IncidenceAlgebra.pointsOn, Finset.sort_range,
    List.range_succ]

end MathlibExt.Geometry.SzemerediTrotter
