/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GENERALIZED ASSIGNMENT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), GENERALIZED ASSIGNMENT
PROBLEM.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment

/-!
# GENERALIZED ASSIGNMENT is NP-complete

Jobs with per-machine resource consumptions and assignment costs, per-machine capacities, and a
cost bound `K`. The question is whether every job can be assigned to one machine so that no
machine's capacity is exceeded and the total assignment cost is at most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GENERALIZED ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted generalizedAssignment_mem_NP :
    generalizedAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GENERALIZED ASSIGNMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), GENERALIZED ASSIGNMENT PROBLEM. -/
public theorem_wanted satDec_polyManyOneRed_generalizedAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec generalizedAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment
