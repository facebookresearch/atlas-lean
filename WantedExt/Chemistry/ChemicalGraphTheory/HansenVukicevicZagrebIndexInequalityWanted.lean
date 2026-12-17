/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Basic.Real.Basic

/-!
# Hansen–Vukičević Zagreb index inequality for chemical graphs

For every chemical graph, a graph of maximum degree at most $4$, the first Zagreb index per
vertex is at most the second Zagreb index per edge, $M_1/n \le M_2/m$. Equality holds for
regular graphs and for semiregular bipartite graphs, and the inequality fails for some graphs
with a vertex of larger degree.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let $G$ be a finite simple
graph on $n \ge 1$ vertices with $m \ge 1$ edges and vertex degrees $d_v$. If $G$ is a chemical
graph, that is $d_v \le 4$ for every vertex $v$, then

$$\frac{M_1(G)}{n} \le \frac{M_2(G)}{m},$$

as real numbers, where $M_1 = \sum_v d_v^2$ and $M_2 = \sum_{uv \in E(G)} d_u d_v$. The
statement allows isolated vertices and several connected components.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
the inequality for all chemical graphs, crediting P. Hansen and D. Vukičević;
S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1) (2011)
17–19, https://doi.org/10.5562/cca1579 (p. 17), which states the inequality for connected
graphs and reports it proved for chemical graphs; P. Hansen and D. Vukičević,
*Comparing the Zagreb indices*, Croatica Chemica Acta 80(2) (2007) 165–168 (not read;
unverified). The statement above, like Liu and You's, has no connectivity hypothesis. -/
public theorem_wanted zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : Fin n, G.degree v ≤ 4) :
    (zagrebFirstIndex G : ℝ) / n ≤ (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **Equality for regular graphs.** If a finite simple graph $G$ on $n \ge 1$ vertices with
$m \ge 1$ edges is $d$-regular, then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $d$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević. The source does not prove the case $d > 4$. -/
public theorem_wanted zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ G.edgeFinset.card) (hreg : G.IsRegularOfDegree d) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **Equality for semiregular bipartite graphs.** Let $G$ be a finite simple graph on $n \ge 1$
vertices with $m \ge 1$ edges whose vertices split into a set $A$ of vertices of degree $a$ and
its complement, of vertices of degree $b$, such that every edge joins a vertex of $A$ to a
vertex outside $A$. Then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $a$ or $b$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević. The source does not prove the case of degrees above
$4$. -/
public theorem_wanted zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ) (A : Set (Fin n))
    (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card) (hA : ∀ v ∈ A, G.degree v = a)
    (hB : ∀ v ∉ A, G.degree v = b) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **The inequality is not valid for all graphs.** For the disjoint union $K_{1,5} \cup K_3$
of the star $K_{1,5}$ and the triangle $K_3$, with $n = 9$ vertices, $m = 8$ edges and a vertex
of degree $5$, one has $M_1 = 42$ and $M_2 = 37$, so that

$$\frac{M_2}{m} = \frac{37}{8} < \frac{14}{3} = \frac{M_1}{n}.$$

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18), which gives $K_{1,5} \cup K_3$ as the
smallest counterexample, found by P. Hansen and D. Vukičević; B. Liu and Z. You, *A survey on
comparing Zagreb indices*, MATCH Communications in Mathematical and in Computer Chemistry 65
(2011) 581–593 (p. 583). The values of $M_1$, $M_2$ and $m$ are computed here. -/
public theorem_wanted zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    zagrebFirstIndex starK15UnionTriangleGraph = 42 ∧
      zagrebSecondIndex starK15UnionTriangleGraph = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9

end WantedExt.Chemistry.ChemicalGraphTheory
