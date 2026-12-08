/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLOSEST STRING is NP-complete

Source:
J. K. Lanctot et al., "Distinguishing string selection problems" (2003); M. Frances and A.
Litman, "On covering problems of codes" (1997).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClosestStringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

/-!
# CLOSEST STRING is NP-complete

A list of binary strings, all of the same length, and a distance bound `d`. The question is
whether there is a center string of the same length within Hamming distance `d` of every given
string.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CLOSEST STRING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted closestString_mem_NP :
    closestStringDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CLOSEST STRING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: J. K. Lanctot et al., "Distinguishing string selection
problems" (2003); M. Frances and A. Litman, "On covering problems of codes" (1997). -/
public theorem_wanted satDec_polyManyOneRed_closestString :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec closestStringDec

end MetaMathlibExt.Complexity.NPComplete.ClosestString
