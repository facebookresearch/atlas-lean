/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# VERTEX RANKING (TREE-DEPTH) is NP-complete

Source:
H. L. Bodlaender, J. S. Deogun, K. Jansen, T. Kloks, D. Kratsch, H. Müller and Zs. Tuza,
"Rankings of graphs", SIAM Journal on Discrete Mathematics 11(1) (1998), 168-181,
doi:10.1137/S0895480195282550;
A. Pothen, "The complexity of optimal elimination trees", Technical Report CS-88-13, Department
of Computer Science, Pennsylvania State University (1988);
I. Karpas, O. Neiman and S. Smorodinsky, "On vertex rankings of graphs and its relatives",
Discrete Mathematics 338(8) (2015), 1460-1467, doi:10.1016/j.disc.2015.03.008, arXiv:1609.06111
(definition, Section 1).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-!
# VERTEX RANKING (TREE-DEPTH) is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`.

QUESTION: does `G` have a vertex ranking with `K` colors, that is, a coloring
`c : V → {1, …, K}` such that for any two distinct vertices `u, v` with `c(u) = c(v)`, every path
between `u` and `v` contains a vertex `w` with `c(w) > c(u)`?

The least such `K` is the vertex ranking number `χ_r(G)`, which equals the tree-depth of `G`:
the minimum height, counted in vertices, of a rooted forest on `V` in which every edge of `G`
joins an ancestor and a descendant (an elimination forest; for a connected graph, an elimination
tree). Bodlaender et al. (1998) introduce the problem as VERTEX RANKING. Karpas, Neiman and
Smorodinsky (Section 1) state the definition used here ("if `c(u) = c(v)` then any simple path
between `u, v` contains a vertex `w` with `c(w) > c(u)`") and record that the problem is NP-hard
on bipartite and co-bipartite graphs, citing Bodlaender et al.; NP-completeness for general
graphs is due to Pothen (1988), whose report was not available. Membership in NP: a ranking is a
certificate, checked by testing, for each color `j` and each pair of vertices of color `j`,
whether they are connected in the graph induced by the vertices of color at most `j`.

The instance, the graph and the simple-graph condition are those of
`WantedExt.Complexity.NPComplete.GraphColoringWanted` (`GraphColoring.GraphColoringInstance`: a
vertex count `n`, vertices `Fin n`, an edge list and the number `K` of colors;
`GraphColoring.Graph`; `GraphColoring.WellFormed`). Colors are `Fin K` (color `j` stands for
`j + 1`), and paths are Mathlib walks with `SimpleGraph.Walk.IsPath`. Taking `u, v` adjacent
shows that a ranking is a proper coloring.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- `c` is a vertex ranking of `G`: any path between two distinct vertices of the same color
contains a vertex of larger color. -/
def IsVertexRanking {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → u ≠ v → c u = c v → ∃ w ∈ p.support, c u < c w

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`
(`GraphColoring.WellFormed`), and `0 < K ≤ n`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- The graph has a vertex ranking with `K` colors. -/
def VertexRankingFeasible (i : GraphColoringInstance) : Prop :=
  ∃ c : Fin i.1 → Fin i.2.2, IsVertexRanking (Graph i) c

open Classical in
/-- VERTEX RANKING as a decision problem over bitstrings. -/
noncomputable def vertexRankingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ VertexRankingFeasible i)
  | none => false

/-- **VERTEX RANKING (TREE-DEPTH) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted vertexRanking_mem_NP :
    vertexRankingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to VERTEX RANKING (TREE-DEPTH).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (1998); Pothen (1988). -/
public theorem_wanted satDec_polyManyOneRed_vertexRanking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec vertexRankingDec

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
