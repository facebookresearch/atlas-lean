/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shared definitions for chemical graph theory statements

The Szeged index of a finite simple graph, used both by the Klavžar–Rajapakse–Gutman
Szeged–Wiener theorem and by the cut method for partial cubes.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

/-- **Vertices strictly closer to one end of an edge.** For a simple graph `G` and vertices
`u v`, the number `n_u(uv) = |{w : d(w, u) < d(w, v)}|` of vertices `w` whose path distance
`SimpleGraph.dist` to `u` is strictly smaller than their distance to `v`. Vertices equidistant
from `u` and `v` are counted in neither `n_u` nor `n_v`. Distances are only meaningful for a
connected graph (`SimpleGraph.dist` is `0` between different components), and the statements
using this count assume connectedness.

Sources: S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*,
Applied Mathematics Letters 9(5) (1996) 45–49, https://doi.org/10.1016/0893-9659(96)00071-7. -/
noncomputable def szegedCloserVertexCount {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {w : V // G.dist w u < G.dist w v}

/-- **Szeged index.** For a simple graph `G` on `Fin n`, the Szeged index
`Sz(G) = ∑_{uv ∈ E} n_u(uv) n_v(uv)`, where `n_u(uv)` is `szegedCloserVertexCount G u v`, the
number of vertices strictly closer to `u` than to `v`. Each edge is listed exactly once, as an
adjacent pair `u < v`; the summand is symmetric in `u` and `v`.

Sources: S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*,
Applied Mathematics Letters 9(5) (1996) 45–49, https://doi.org/10.1016/0893-9659(96)00071-7;
A. A. Dobrynin, I. Gutman and G. Dömötör, *A Wiener-type graph invariant for some bipartite
graphs*, Applied Mathematics Letters 8 (1995) 57–62,
https://doi.org/10.1016/0893-9659(95)00067-z. -/
noncomputable def szegedIndexOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.Adj u v then
      szegedCloserVertexCount G u v * szegedCloserVertexCount G v u
    else 0

end Domains.Chemistry.ChemicalGraphTheory
