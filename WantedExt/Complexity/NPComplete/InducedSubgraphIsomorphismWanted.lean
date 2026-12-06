/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INDUCED SUBGRAPH ISOMORPHISM is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), INDUCED SUBGRAPH
ISOMORPHISM.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

/-!
# INDUCED SUBGRAPH ISOMORPHISM is NP-complete

Two undirected graphs, pattern `H` and host `G`. The question is whether `H` is an induced
subgraph of `G`: an injective map from the vertices of `H` to those of `G` preserving adjacency
in both directions.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from CLIQUE (`Cslib.Complexity.Karp.cliqueDec`).
-/

/-- **INDUCED SUBGRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted inducedSubgraphIsomorphism_mem_NP :
    inducedSubgraphIsomorphismDec ∈ Cslib.Complexity.NP

/-- **CLIQUE reduces to INDUCED SUBGRAPH ISOMORPHISM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), INDUCED SUBGRAPH ISOMORPHISM. -/
public theorem_wanted cliqueDec_polyManyOneRed_inducedSubgraphIsomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec inducedSubgraphIsomorphismDec

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism
