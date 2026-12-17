/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem

Among graphs on $n \ge 2$ vertices without isolated vertices, the Randić connectivity index is
at least $\sqrt{n - 1}$, with equality exactly for the star $K_{1,n-1}$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Bollobás–Erdős extremal Randić connectivity index theorem.** Let $G$ be a finite simple
graph on $n \ge 2$ vertices with no isolated vertices, so that every vertex degree $d_v$ is at
least $1$. Then its Randić index $R(G) = \sum_{uv \in E(G)} 1/\sqrt{d_u d_v}$ satisfies
$R(G) \ge \sqrt{n - 1}$, with equality if and only if $G$ is isomorphic to the star
$K_{1,n-1}$, the graph in which one vertex is adjacent to every other vertex and there are no
other edges.

Source: X. Li and Y. Shi, *A survey on the Randić index*, MATCH Communications in Mathematical
and in Computer Chemistry 59 (2008) 127–156 (Theorem 2.13, p. 131), which states that the star
attains the minimum of $R$ over the graphs of order $n$ without isolated vertices, crediting
B. Bollobás and P. Erdős and, independently, L. Pavlović and I. Gutman. The characterization of
equality: B. Bollobás and P. Erdős, *Graphs of extremal weights*, Ars Combinatoria 50 (1998)
225–233 (not read; unverified). -/
public theorem_wanted sqrt_sub_one_le_randicConnectivityIndex (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicConnectivityIndex G ∧
      (randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (G ≃g SimpleGraph.starGraph c))

end WantedExt.Chemistry.ChemicalGraphTheory
