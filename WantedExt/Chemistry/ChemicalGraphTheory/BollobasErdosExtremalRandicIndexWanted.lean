/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem

Among graphs on `n ≥ 2` vertices without isolated vertices, the Randić connectivity index
`∑_{uv ∈ E} (d_u d_v)^{-1/2}` is at least `√(n - 1)`, with equality exactly for the star
`K_{1, n - 1}`.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Randić connectivity index.** For a finite simple graph `G` on `Fin n` with vertex degrees
`d_v`, the Randić (connectivity, or branching) index `R(G) = ∑_{uv ∈ E} 1 / √(d_u d_v)`, each
edge being listed exactly once as an adjacent pair `u < v`. Both ends of an edge have positive
degree, so every summand is a positive real number.

Sources: Béla Bollobás and Paul Erdős, *Graphs of extremal weights*, Ars Combinatoria 50 (1998)
225–233; Béla Bollobás, Paul Erdős and Amites Sarkar, *Extremal graphs for weights*, Discrete
Mathematics 200(1–3) (1999) 5–19, https://doi.org/10.1016/s0012-365x(98)00320-3. -/
noncomputable def randicConnectivityIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0

/-- **Bollobás–Erdős extremal Randić connectivity index theorem.** Let `G` be a finite simple
graph on `Fin n` with `n ≥ 2` vertices and no isolated vertices (every degree is at least `1`,
hence `1 ≤ d_v ≤ n - 1`). Then its Randić index `R(G) = ∑_{uv ∈ E} 1 / √(d_u d_v)` satisfies
`R(G) ≥ √(n - 1)`, with equality if and only if `G` is isomorphic to the star `K_{1, n - 1}`
(to `SimpleGraph.starGraph c` for some vertex `c`). For `n = 2` the only such graph is
`K₂ = K_{1, 1}`, with `R = 1`. The hypothesis on isolated vertices cannot be dropped: the
edgeless graph has `R = 0`.

Sources: Béla Bollobás and Paul Erdős, *Graphs of extremal weights*, Ars Combinatoria 50 (1998)
225–233; Béla Bollobás, Paul Erdős and Amites Sarkar, *Extremal graphs for weights*, Discrete
Mathematics 200(1–3) (1999) 5–19, https://doi.org/10.1016/s0012-365x(98)00320-3. -/
public theorem_wanted sqrt_sub_one_le_randicConnectivityIndex (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicConnectivityIndex G ∧
      (randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (G ≃g SimpleGraph.starGraph c))

end WantedExt.Chemistry.ChemicalGraphTheory
