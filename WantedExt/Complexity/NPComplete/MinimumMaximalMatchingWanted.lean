/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM MAXIMAL MATCHING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT10] MINIMUM MAXIMAL
MATCHING;
M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on
Applied Mathematics 38 (1980), 364-372, doi:10.1137/0138030.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

/-!
# MINIMUM MAXIMAL MATCHING is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |E|`. QUESTION: is there a subset
`E' ⊆ E` with `|E'| ≤ K` such that `E'` is a maximal matching, that is, no two edges of `E'`
share a common endpoint and every edge in `E - E'` shares a common endpoint with some edge
of `E'`?

The matching `E'` is a Mathlib subgraph `M` of `G` with `M.IsMatching`; its edge set is
`M.edgeSet ⊆ E`. Under `WellFormed` the edge list has one entry per edge, so its length is
`|E|`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM MAXIMAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumMaximalMatching_mem_NP :
    minimumMaximalMatchingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM MAXIMAL MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril
(1980). -/
public theorem_wanted satDec_polyManyOneRed_minimumMaximalMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumMaximalMatchingDec

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
