/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.AlignmentConflictThresholdRoundingWanted

open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

/-- Threshold rounding gives a four-approximation for the finite alignment-conflict
hypergraph: vertices are contig-to-molecule alignments, and edges are conflicting
quadruples whose relative orientations disagree or whose inter-contig distances
differ significantly. Each edge has at most four vertices, and confidence weights
are nonnegative.

Let `x` be an optimal solution of the fractional vertex-cover LP, with coordinates
in `[0, 1]` and sum at least one on every edge. Scan exactly the vertices with
`1 / 4 ≤ x v`, once each, in nonincreasing order of `x`. Keep a vertex exactly when
it hits an edge not covered by earlier choices. The resulting set is contained in
the threshold set, covers every edge, and has weight at most four times that of a
minimum-weight integral vertex cover `Copt`. Finiteness makes the LP and scan finite;
equal fractional values may be scanned in either order.

Source: W. Pan, S. I. Wanamaker, A. M. V. Ah-Fong, H. S. Judelson and S. Lonardi,
"Novo&Stitch: accurate reconciliation of genome assemblies via optical maps",
Bioinformatics (2018), Section 3.1.1 (Algorithm 1 and Theorem 1) and Section 3.1.2
(Definition 2 and Theorem 3), https://doi.org/10.1093/bioinformatics/bty255. -/
public theorem_wanted alignmentConflict_four_approx
    (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (w x : V → ℝ) (hrank : ∀ e ∈ E, e.card ≤ 4) (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover E w x) (L : List V)
    (hscan : L.toFinset = thresholdSet x 4) (honce : L.Nodup)
    (horder : L.Pairwise (fun u v => x v ≤ x u)) (Copt : Finset V)
    (hCopt : IsVertexCover E Copt)
    (hmin : IsMinOn (coverWeight w) {C | IsVertexCover E C} Copt) :
    let C := greedyPrune E L
    C ⊆ thresholdSet x 4 ∧ IsVertexCover E C ∧ coverWeight w C ≤ 4 * coverWeight w Copt

end WantedExt.Biology.AlignmentConflictThresholdRoundingWanted
