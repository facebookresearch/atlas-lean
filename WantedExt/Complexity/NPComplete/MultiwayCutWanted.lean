/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIWAY CUT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MULTIWAY CUT; E. Dahlhaus
et al., "The complexity of multiterminal cuts" (1994).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiwayCutDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCut

/-!
# MULTIWAY CUT is NP-complete

An undirected graph, a list of terminals, and a bound `K`. The question is whether the
terminals can be pairwise separated by removing at most `K` edges, witnessed by an assignment
of every vertex to one terminal's part, sending each terminal to its own part, with at most `K`
cut edges, stated by forbidding `K + 1` cut edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MULTIWAY CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted multiwayCut_mem_NP :
    multiwayCutDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MULTIWAY CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MULTIWAY CUT; E. Dahlhaus et al., "The complexity of multiterminal cuts"
(1994). -/
public theorem_wanted satDec_polyManyOneRed_multiwayCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiwayCutDec

end MetaMathlibExt.Complexity.NPComplete.MultiwayCut
