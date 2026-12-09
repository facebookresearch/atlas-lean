/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BICLIQUE EDGE COVER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BICLIQUE COVER.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

/-!
# BICLIQUE EDGE COVER is NP-complete

A bipartite graph (left vertices `0, …, L - 1`, right vertices `0, …, R - 1`) and a bound `K`.
The question is whether all edges can be covered by at most `K` complete bipartite subgraphs
(bicliques), each given by a left set and a right set with all cross pairs present as edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BICLIQUE EDGE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted bicliqueEdgeCover_mem_NP :
    bicliqueEdgeCoverDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BICLIQUE EDGE COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BICLIQUE COVER. -/
public theorem_wanted satDec_polyManyOneRed_bicliqueEdgeCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bicliqueEdgeCoverDec

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
