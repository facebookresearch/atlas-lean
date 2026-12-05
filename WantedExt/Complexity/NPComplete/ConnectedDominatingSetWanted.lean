/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED DOMINATING SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), CONNECTED DOMINATING SET.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

/-!
# CONNECTED DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some dominating set of at most `K`
vertices induces a connected subgraph: any two vertices of the set are joined by a path whose
vertices all lie in the set.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from VERTEX COVER (`Cslib.Complexity.Karp.vertexCoverDec`).
-/

/-- **CONNECTED DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted connectedDominatingSet_mem_NP :
    connectedDominatingSetDec ∈ Cslib.Complexity.NP

/-- **VERTEX COVER reduces to CONNECTED DOMINATING SET.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), CONNECTED DOMINATING SET. -/
public theorem_wanted vertexCoverDec_polyManyOneRed_connectedDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec connectedDominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
