/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ODD CYCLE TRANSVERSAL is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), ODD CYCLE TRANSVERSAL
(vertex deletion to a bipartite graph).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

/-!
# ODD CYCLE TRANSVERSAL is NP-complete

An undirected graph and a bound `K`. The question is whether at most `K` vertices can be
removed to make the graph bipartite, witnessed by a two-coloring of the remaining vertices.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ODD CYCLE TRANSVERSAL belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted oddCycleTransversal_mem_NP :
    oddCycleTransversalDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ODD CYCLE TRANSVERSAL.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), ODD CYCLE TRANSVERSAL (vertex deletion to a bipartite graph). -/
public theorem_wanted satDec_polyManyOneRed_oddCycleTransversal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec oddCycleTransversalDec

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
