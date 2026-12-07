/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EDGE DOMINATING SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EDGE DOMINATING SET; M.
Yannakakis and F. Gavril, "Edge dominating sets in graphs" (1980).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

/-!
# EDGE DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some set of at most `K` edges
dominates all edges: every edge shares an endpoint with an edge in the set.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EDGE DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted edgeDominatingSet_mem_NP :
    edgeDominatingSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EDGE DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EDGE DOMINATING SET; M. Yannakakis and F. Gavril, "Edge dominating sets in
graphs" (1980). -/
public theorem_wanted satDec_polyManyOneRed_edgeDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeDominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
