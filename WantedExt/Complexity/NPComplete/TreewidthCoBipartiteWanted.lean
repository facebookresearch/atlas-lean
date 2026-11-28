/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TREEWIDTH OF CO-BIPARTITE GRAPHS is NP-complete

Source:
S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024;
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is NP-complete on cubic
graphs (and related results)": Section 2 defines co-bipartite graphs, Corollary 3.2 states
"Treewidth is NP-complete on co-bipartite graphs", and the introduction attributes this to
Arnborg, Corneil and Proskurowski: "their proof also gives NP-completeness on co-bipartite
graphs").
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

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-!
# TREEWIDTH OF CO-BIPARTITE GRAPHS is NP-complete

INSTANCE: a co-bipartite graph `G = (V, E)` and an integer `K`.
QUESTION: is the treewidth of `G` at most `K`?

This is TREEWIDTH (`WantedExt.Complexity.NPComplete.TreewidthWanted`) restricted to co-bipartite
graphs: the instance type, graph, well-formedness and question are those of that module, and
the restriction is added to well-formedness. Bodlaender et al. (Section 2): "A graph `G` is
co-bipartite if `V(G) = A ∪ B` with `A` a clique and `B` a clique (that is, the complement of
`G` is bipartite)." The restriction is stated as Mathlib's `SimpleGraph.IsBipartite` (a proper
2-coloring) of the complement `(Graph i)ᶜ`: the two color classes of the complement are the
cliques `A` and `B` of `G`. ISGCI (class `gc_486`) records TREEWIDTH as NP-complete on this
class, citing Arnborg, Corneil and Proskurowski (1987) and Bodlaender and Thilikos (1997).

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
graph is co-bipartite: its complement is bipartite, so its vertices split into two cliques. -/
def CoBipartiteWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ (Graph i)ᶜ.IsBipartite

open Classical in
/-- TREEWIDTH OF CO-BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthCoBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (CoBipartiteWellFormed i ∧ TreewidthFeasible i)
  | none => false

/-- **TREEWIDTH OF CO-BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted treewidthCoBipartite_mem_NP :
    treewidthCoBipartiteDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TREEWIDTH OF CO-BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Arnborg, Corneil and Proskurowski (1987); Bodlaender et al.
(2025), Corollary 3.2. -/
public theorem_wanted satDec_polyManyOneRed_treewidthCoBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthCoBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
