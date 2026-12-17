/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOTAL TARDINESS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), TOTAL TARDINESS (1||sum
T_j); J. Du and J. Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard" (1990).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

/-!
# TOTAL TARDINESS is NP-complete

Jobs with processing times and due dates, and a bound `K`. The question is whether some
ordering has total tardiness at most `K`, where a job's tardiness is the excess of its
completion time over its due date (zero if on time), computed by a fold over the ordering.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted totalTardiness_mem_NP :
    totalTardinessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOTAL TARDINESS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), TOTAL TARDINESS (1||sum T_j); J. Du and J. Y.-T. Leung, "Minimizing total
tardiness on one machine is NP-hard" (1990). -/
public theorem_wanted satDec_polyManyOneRed_totalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalTardinessDec

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
