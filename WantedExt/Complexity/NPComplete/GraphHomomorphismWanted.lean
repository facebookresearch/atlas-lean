/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH HOMOMORPHISM is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), GRAPH HOMOMORPHISM; P.
Hell and J. Nesetril, "On the complexity of H-coloring" (1990).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

/-!
# GRAPH HOMOMORPHISM is NP-complete

Two undirected graphs `G` and `H`. The question is whether there is a homomorphism `G → H`: a
map from the vertices of `G` to those of `H` sending every edge of `G` to an edge of `H`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GRAPH HOMOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted graphHomomorphism_mem_NP :
    graphHomomorphismDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH HOMOMORPHISM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), GRAPH HOMOMORPHISM; P. Hell and J. Nesetril, "On the complexity of
H-coloring" (1990). -/
public theorem_wanted satDec_polyManyOneRed_graphHomomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphHomomorphismDec

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism
