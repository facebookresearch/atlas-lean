/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# QUADRATIC ASSIGNMENT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), QUADRATIC ASSIGNMENT
PROBLEM; S. Sahni and T. Gonzalez, "P-complete approximation problems" (1976).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticAssignmentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment

/-!
# QUADRATIC ASSIGNMENT is NP-complete

Nonnegative integer flow and distance matrices and a bound `K`. The question is whether some
permutation (assignment of facilities to locations) has total cost at most `K`: the sum over
all pairs of flow times distance between the assigned locations.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **QUADRATIC ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted quadraticAssignment_mem_NP :
    quadraticAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to QUADRATIC ASSIGNMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), QUADRATIC ASSIGNMENT PROBLEM; S. Sahni and T. Gonzalez, "P-complete
approximation problems" (1976). -/
public theorem_wanted satDec_polyManyOneRed_quadraticAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment
