/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTIAL FEEDBACK EDGE SET for bipartite graphs with fixed `L ≥ 4` is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT9] PARTIAL
FEEDBACK EDGE SET, comment;
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proc. 10th
Annual ACM Symposium on Theory of Computing (1978), 253-264,
doi:10.1145/800133.804355.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedLDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedL

/-!
# PARTIAL FEEDBACK EDGE SET for bipartite graphs with fixed `L ≥ 4` is NP-complete

For a fixed constant `L ≥ 4`: given a bipartite graph `G = (V, E)` and a positive integer
`K ≤ |E|`, is there a subset `E' ⊆ E` with `|E'| ≤ K` such that `E'` contains at least one edge
from every circuit of length `L` or less in `G`?

Garey and Johnson's comment on [GT9]: "Remains NP-complete for any fixed L ≥ 3 and for
bipartite graphs (with fixed L ≥ 4)." This is the restriction of PARTIAL FEEDBACK EDGE SET
(`CSLibExt.Complexity.NPComplete.PartialFeedbackEdgeSetDefs`) to bipartite graphs, with `L`
no longer part of the instance. The instance is the graph and `K`; `withBound i L` appends the
fixed `L` to obtain an instance of that problem, whose `WellFormed` (including the source's
`L ≤ |V|`) and `PartialFeedbackEdgeSetFeasible` are reused unchanged, and `WellFormed` here adds
that the graph is bipartite (Mathlib's `SimpleGraph.IsBipartite`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- **PARTIAL FEEDBACK EDGE SET for bipartite graphs belongs to NP for every fixed `L ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted partialFeedbackEdgeSetBipartiteFixedL_mem_NP (L : ℕ) (hL : 4 ≤ L) :
    bipartiteFixedLDec L ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTIAL FEEDBACK EDGE SET for bipartite graphs for every fixed `L ≥ 4`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT9], comment; Yannakakis
(1978). -/
public theorem_wanted satDec_polyManyOneRed_partialFeedbackEdgeSetBipartiteFixedL (L : ℕ)
    (hL : 4 ≤ L) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (bipartiteFixedLDec L)

end MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedL
