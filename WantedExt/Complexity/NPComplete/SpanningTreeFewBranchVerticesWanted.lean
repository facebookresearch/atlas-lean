/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SPANNING TREE WITH AT MOST K BRANCH VERTICES is NP-complete

Source:
L. Gargano, M. Hammar, P. Hell, L. Stacho and U. Vaccaro, "Spanning spiders and
light-splitting switches", Discrete Mathematics 285 (2004), 83-95,
doi:10.1016/j.disc.2004.04.005 (Section 2).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

/-!
# SPANNING TREE WITH AT MOST K BRANCH VERTICES is NP-complete

INSTANCE: a graph `G = (V, E)` and a nonnegative integer `K`. QUESTION: does `G` have a spanning
tree with at most `K` branch vertices, that is, vertices of degree greater than two in the tree?

Gargano, Hammar, Hell, Stacho and Vaccaro write `s(G)` for the least number of branch vertices
of a spanning tree of a connected graph `G`; `s(G) = 0` exactly when `G` has a Hamiltonian path,
and a spanning tree with at most one branch vertex is a spanning spider. They prove that
recognizing graphs with a spanning spider (`s(G) ≤ 1`) is NP-complete (Proposition 1); with `K`
part of the instance the problem contains this case (`K = 1`), and also HAMILTONIAN PATH at
`K = 0`. Membership in NP: a spanning tree is a certificate.

The graph is `edgeGraph n E` on `Fin n` for an edge list `E`. A spanning tree is a subgraph
`T ≤ G` on all of `Fin n` that is a tree (Mathlib's `SimpleGraph.IsTree`), and its branch
vertices are those with `2 < T.degree v`. A graph with no vertices has no spanning tree here,
since Mathlib's trees are nonempty.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`spanningTreeFewBranchVertices_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_spanningTreeFewBranchVertices`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted spanningTreeFewBranchVertices_mem_NP :
    spanningTreeFewBranchVerticesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SPANNING TREE WITH AT MOST K BRANCH VERTICES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gargano, Hammar, Hell, Stacho and Vaccaro (2004). -/
public theorem_wanted satDec_polyManyOneRed_spanningTreeFewBranchVertices :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec spanningTreeFewBranchVerticesDec

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
