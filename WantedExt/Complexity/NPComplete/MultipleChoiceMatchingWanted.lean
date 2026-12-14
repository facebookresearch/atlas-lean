/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPLE CHOICE MATCHING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT55] MULTIPLE CHOICE MATCHING;
A. Itai, M. Rodeh and S. L. Tanimoto, "Some matching problems for bipartite graphs",
Journal of the ACM 25 (1978), 517-525, doi:10.1145/322092.322093;
A. Itai and M. Rodeh, "Some matching problems", Automata, Languages and Programming (ICALP
1977), Lecture Notes in Computer Science 52, Springer (1977), 258-268,
doi:10.1007/3-540-08342-1_20.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching

/-!
# MULTIPLE CHOICE MATCHING is NP-complete

Given a graph `G = (V, E)`, a partition of `E` into disjoint sets `E₁, E₂, ..., E_J`, and a
positive integer `K`, is there a subset `E' ⊆ E` with `|E'| ≥ K` such that no two edges in
`E'` share a common vertex and such that `E'` contains at most one edge from each `Eᵢ`?

The vertices are `0, ..., n - 1`. Each edge is listed once, as a triple `(u, v, c)` saying
that the edge `{u, v}` lies in the class `E_c`; the classes are the sets of edges sharing a
label, so the labels give a partition of `E` into disjoint sets. The subset `E'` is the edge
set of a subgraph `M` of `G` that is a matching (`SimpleGraph.Subgraph.IsMatching`), which
holds exactly when no two of its edges share a vertex.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MULTIPLE CHOICE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted multipleChoiceMatching_mem_NP :
    multipleChoiceMatchingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MULTIPLE CHOICE MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT55]; Itai, Rodeh and Tanimoto
(1978); Itai and Rodeh (1977). -/
public theorem_wanted satDec_polyManyOneRed_multipleChoiceMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleChoiceMatchingDec

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching
