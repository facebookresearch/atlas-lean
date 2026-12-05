/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM TEST SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MINIMUM TEST COLLECTION;
A. De Bonis, L. Gargano, and U. Vaccaro, "Generalized framework for test set problems" (1997).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumTestSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSet

/-!
# MINIMUM TEST SET is NP-complete

A universe of size `n`, a list of subsets (tests), and a bound `K`. The question is whether at
most `K` tests distinguish every pair of universe elements: for distinct elements `a, b`, some
chosen test contains exactly one of them.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM TEST SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted minimumTestSet_mem_NP :
    minimumTestSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM TEST SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM TEST COLLECTION; A. De Bonis, L. Gargano, and U. Vaccaro,
"Generalized framework for test set problems" (1997). -/
public theorem_wanted satDec_polyManyOneRed_minimumTestSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTestSetDec

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
