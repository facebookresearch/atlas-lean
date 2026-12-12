/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Hansen–Vukičević Zagreb index inequality for chemical graphs

For every chemical graph (maximum degree at most `4`) the first Zagreb index per vertex is at
most the second Zagreb index per edge, `M₁ / n ≤ M₂ / m`. Equality holds for regular graphs and
semiregular bipartite graphs, and the inequality fails for some graphs with larger degrees.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **First Zagreb index.** For a finite simple graph `G` on `Fin n` with degrees `d_v`,
`M₁(G) = ∑_{v ∈ V} d_v²`.

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168. -/
def zagrebFirstIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v : Fin n, G.degree v ^ 2

/-- **Second Zagreb index.** For a finite simple graph `G` on `Fin n` with degrees `d_v`,
`M₂(G) = ∑_{uv ∈ E} d_u d_v`, each edge being listed exactly once as an adjacent pair `u < v`.

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168. -/
def zagrebSecondIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then G.degree u * G.degree v else 0

/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let `G` be a finite simple
graph on `Fin n` with `n ≥ 1` vertices, `m = |E| ≥ 1` edges and degrees `d_v`. If `G` is a
chemical graph, i.e. `d_v ≤ 4` for every vertex `v` (isolated vertices and several components
are allowed), then `M₁(G) / n ≤ M₂(G) / m` (as real numbers), where `M₁ = ∑_v d_v²` and
`M₂ = ∑_{uv ∈ E} d_u d_v`.

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168; Lingli Sun and Ting Chen, *Comparing the Zagreb indices for graphs
with small difference between the maximum and minimum degrees*, Discrete Applied Mathematics
157(7) (2009) 1650–1654, https://doi.org/10.1016/j.dam.2008.10.007; Sanja Stevanović, *On a
Relation Between the Zagreb Indices*, Croatica Chemica Acta (2011) 17–19,
https://doi.org/10.5562/cca1579. -/
public theorem_wanted zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : Fin n, G.degree v ≤ 4) :
    (zagrebFirstIndex G : ℝ) / n ≤ (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **Equality for regular graphs.** If a finite simple graph `G` on `Fin n` with `n ≥ 1`
vertices and `m ≥ 1` edges is `d`-regular, then `M₁(G) / n = M₂(G) / m` (both are `d²`). No
degree bound is needed.

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168. -/
public theorem_wanted zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ G.edgeFinset.card) (hreg : G.IsRegularOfDegree d) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **Equality for semiregular bipartite graphs.** Let `G` be a finite simple graph on `Fin n`
with `n ≥ 1` vertices and `m ≥ 1` edges that is `(a, b)`-semiregular bipartite: its vertices
split into a part `A`, all of degree `a`, and the complementary part, all of degree `b`, and
every edge joins `A` to its complement (so each edge joins a vertex of degree `a` to one of
degree `b`; stars are an example). Then `M₁(G) / n = M₂(G) / m` (both are `a b`).

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168. -/
public theorem_wanted zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ) (A : Set (Fin n))
    (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card) (hA : ∀ v ∈ A, G.degree v = a)
    (hB : ∀ v ∉ A, G.degree v = b) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card

/-- **The disjoint union `K_{1, 5} ∪ K₃`** on `Fin 9`: vertex `0` is the centre of a star whose
leaves are `1, …, 5`, and `6, 7, 8` form a triangle; there are no other edges. -/
def starK15UnionTriangleGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)

/-- Adjacency in `starK15UnionTriangleGraph` is decidable. -/
instance : DecidableRel starK15UnionTriangleGraph.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)).Adj

/-- **The inequality is not valid for all graphs.** For the disjoint union `K_{1, 5} ∪ K₃`
(`n = 9` vertices, `m = 8` edges, maximum degree `5 > 4`) one has `M₁ = 42` and `M₂ = 37`, so
`M₁ / n = 14 / 3 > 37 / 8 = M₂ / m`.

Sources: Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica
Acta 80(2) (2007) 165–168. -/
public theorem_wanted zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    zagrebFirstIndex starK15UnionTriangleGraph = 42 ∧
      zagrebSecondIndex starK15UnionTriangleGraph = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9

end WantedExt.Chemistry.ChemicalGraphTheory
