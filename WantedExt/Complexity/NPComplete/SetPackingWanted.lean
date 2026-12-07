/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SET PACKING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SET PACKING; R. M. Karp,
"Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetPacking

/-!
# SET PACKING is NP-complete

A list of subsets of a universe of size `n` and a bound `K`. The question is whether at least
`K` of the subsets are pairwise disjoint. The chosen sublist must have no duplicate sets: two
copies of the same set do not count as disjoint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from INDEPENDENT SET (`Cslib.Complexity.Karp.indSetDec`).
-/

/-- **SET PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted setPacking_mem_NP :
    setPackingDec ∈ Cslib.Complexity.NP

/-- **INDEPENDENT SET reduces to SET PACKING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET PACKING; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem_wanted indSetDec_polyManyOneRed_setPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.indSetDec setPackingDec

end MetaMathlibExt.Complexity.NPComplete.SetPacking
