/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHORTEST PATH WITH FORBIDDEN PAIRS is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), entry SHORTEST PATH WITH FORBIDDEN PAIRS in its graph theory section (decision
version);
V. Kann, "Polynomially bounded minimization problems that are hard to approximate", Nordic
Journal of Computing 1 (1994), 317-331 (conference version: ICALP 1993, LNCS 700, 52-63,
doi:10.1007/3-540-56939-1_61);
H. N. Gabow, S. N. Maheshwari and L. J. Osterweil, "On two problems in the generation of program
test paths", IEEE Transactions on Software Engineering SE-2(3) (1976), 227-231,
doi:10.1109/TSE.1976.233819;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT54] PATH WITH FORBIDDEN PAIRS.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

/-!
# SHORTEST PATH WITH FORBIDDEN PAIRS is NP-complete

INSTANCE: a graph `G = (V, E)`, a collection `C = {(a₁, b₁), …, (aₘ, bₘ)}` of pairs of vertices
from `V`, an initial vertex `s ∈ V`, a final vertex `f ∈ V`, and a positive integer `K`.
QUESTION: is there a simple path from `s` to `f` in `G` that contains at most one vertex from
each pair in `C` and has at most `K` edges?

This is the decision version of the compendium's SHORTEST PATH WITH FORBIDDEN PAIRS (undirected
graph, measure the number of edges of the path). Kann (1994) proves the optimization problem NPO
PB-complete and attributes the definition and the NP-completeness of the shortest and longest
path with forbidden pairs problems to Gabow, Maheshwari and Osterweil (1976); Kann's measure
counts the vertices of the path, one more than its edges. The existence question without a
length bound is Garey and Johnson's PATH WITH FORBIDDEN PAIRS ([GT54],
`PathWithForbiddenPairsWanted`, directed graphs). The undirected question is NP-hard as well:
for a 3-CNF formula with clauses `C₁, …, Cₘ` (`m ≥ 1`), take vertices `c₀, …, cₘ` and, for each
literal occurrence in `Cⱼ`, one vertex adjacent to `cⱼ₋₁` and `cⱼ`; with `s = c₀`, `f = cₘ`, the
pairs of occurrences of complementary literals, and `K = 2m`, every simple `s`-`f` path passes
`c₀, …, cₘ` in order through one occurrence per clause, so such a path exists if and only if the
formula is satisfiable. The companion maximization problem is
`LongestPathWithForbiddenPairsWanted`.

The vertices are `0, …, n - 1`; the edges are a simple edge list (no loops, no repeated edge in
either orientation, endpoints below `n`), as in `LongestPathWithForbiddenPairsWanted`, and the
pairs are a list of pairs of vertices below `n`. A simple path from `s` to `f` is a list of
distinct vertices that starts at `s`, ends at `f`, and joins consecutive vertices by an edge
(`List.IsChain`); for `s = f` the one-vertex path `[s]` counts. Its number of edges is its
length minus one. "At most one vertex from each pair" means, as in
`PathWithForbiddenPairsWanted`, that a path containing both `aⱼ` and `bⱼ` has `aⱼ = bⱼ`.
`WellFormed` requires `0 < K` (the source's "positive integer K").

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`shortestPathWithForbiddenPairs_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_shortestPathWithForbiddenPairs`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **SHORTEST PATH WITH FORBIDDEN PAIRS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted shortestPathWithForbiddenPairs_mem_NP :
    shortestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SHORTEST PATH WITH FORBIDDEN PAIRS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, SHORTEST PATH WITH FORBIDDEN PAIRS;
Kann (1994); Gabow, Maheshwari and Osterweil (1976); Garey and Johnson (1979), [GT54]. -/
public theorem_wanted satDec_polyManyOneRed_shortestPathWithForbiddenPairs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortestPathWithForbiddenPairsDec

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
