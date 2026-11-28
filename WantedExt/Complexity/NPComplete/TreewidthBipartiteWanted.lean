/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TREEWIDTH OF BIPARTITE GRAPHS is NP-complete

Source:
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is NP-complete on cubic
graphs (and related results)", Section 1: "As the treewidth of a graph (without parallel edges)
does not change under subdivision of edges, it easily follows and is well known that Treewidth
is NP-complete on bipartite graphs");
H. L. Bodlaender, "A tourist guide through treewidth", Acta Cybernetica 11 (1993), 1-21
(Table 1: TREEWIDTH is NP-complete on bipartite graphs);
S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (TREEWIDTH
on arbitrary graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.TreewidthWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-!
# TREEWIDTH OF BIPARTITE GRAPHS is NP-complete

INSTANCE: a bipartite graph `G = (V, E)` and an integer `K`.
QUESTION: is the treewidth of `G` at most `K`?

This is TREEWIDTH (`WantedExt.Complexity.NPComplete.TreewidthWanted`) restricted to bipartite
graphs: the instance type, graph, well-formedness and question are those of that module, and
the restriction is added to well-formedness. ISGCI (class `gc_69`): "A graph is bipartite if its
vertex set can be partitioned into 2 independent sets." The restriction is Mathlib's
`SimpleGraph.IsBipartite` (a proper coloring with 2 colors, whose color classes are the two
independent sets). Bodlaender et al. derive the hardness from TREEWIDTH on arbitrary graphs
(Arnborg, Corneil and Proskurowski): subdividing every edge of a simple graph gives a bipartite
graph with the same treewidth. ISGCI records TREEWIDTH as NP-complete on this class, citing
Bodlaender (1993).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is bipartite: its vertices split into two independent sets. -/
def BipartiteWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsBipartite

open Classical in
/-- TREEWIDTH OF BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (BipartiteWellFormed i ∧ TreewidthFeasible i)
  | none => false

/-- **TREEWIDTH OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted treewidthBipartite_mem_NP :
    treewidthBipartiteDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TREEWIDTH OF BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (2025), Section 1; Bodlaender (1993),
Table 1; Arnborg, Corneil and Proskurowski (1987). -/
public theorem_wanted satDec_polyManyOneRed_treewidthBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
