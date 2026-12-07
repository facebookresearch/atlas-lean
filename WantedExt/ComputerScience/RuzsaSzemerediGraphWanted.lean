/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.ComputerScience.RuzsaSzemerediGraphWanted

/-- **Ruzsa–Szemerédi graphs.** Construct the predicate for a simple graph to be an
`(r, t)`-Ruzsa–Szemerédi graph: `r` and `t` are positive, and its entire edge set is the
disjoint union of `t` induced matchings, each with exactly `r` edges and `2 * r` endpoints.
Each matching is induced in the ambient graph. Different matching classes may share
vertices; only their edge sets must be disjoint. The predicate is false for zero parameters.
The ambient vertex type is arbitrary, so isolated vertices need not form a finite set.

Dense Ruzsa–Szemerédi graphs supply hard instances for single-pass streaming matching
lower bounds; this declaration specifies the graph predicate without a density bound.

Sources: Imre Z. Ruzsa and Endre Szemerédi, *Triple systems with no six points carrying
three triangles*, Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely 1976),
Colloq. Math. Soc. János Bolyai 18 (1978); Michael Kapralov, *Space Lower Bounds for
Approximating Maximum Matching in the Edge Arrival Model*, SODA (2021),
https://arxiv.org/abs/2103.11669. -/
def_wanted ruzsaSzemerediGraphPredicate {V : Type*} (r t : ℕ) :
    { P : SimpleGraph V → Prop // ∀ H : SimpleGraph V,
      P H ↔ 0 < r ∧ 0 < t ∧ ∃ M : Fin t → H.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).edgeSet.ncard = r ∧
          (M i).verts.ncard = 2 * r ∧ (M i).IsInduced) ∧
        (∀ i j, i ≠ j → Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = H.edgeSet }

end MathlibExt.ComputerScience.RuzsaSzemerediGraphWanted
