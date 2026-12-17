/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TRAVELING SALESPERSON (ASYMMETRIC) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), TRAVELING SALESPERSON
PROBLEM (asymmetric).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

/-!
# TRAVELING SALESPERSON (ASYMMETRIC) is NP-complete

An integer-weighted complete directed graph, given by a weight matrix with zero diagonal (not
assumed symmetric), and a bound `B`. The question is whether there is a directed tour visiting
every vertex exactly once whose total weight, including the return to the start, is at most
`B`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted asymmetricTsp_mem_NP :
    asymmetricTspDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TRAVELING SALESPERSON (ASYMMETRIC).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), TRAVELING SALESPERSON PROBLEM (asymmetric). -/
public theorem_wanted satDec_polyManyOneRed_asymmetricTsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec asymmetricTspDec

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
