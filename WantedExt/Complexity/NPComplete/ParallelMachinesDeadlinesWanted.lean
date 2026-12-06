/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARALLEL MACHINES WITH DEADLINES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARALLEL MACHINE
SCHEDULING WITH DEADLINES.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

/-!
# PARALLEL MACHINES WITH DEADLINES is NP-complete

Jobs with processing times and deadlines, and a number `m` of identical parallel machines. The
question is whether there are start times and machine assignments so that every job completes
by its deadline and no machine runs two jobs at once.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARALLEL MACHINES WITH DEADLINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted parallelMachinesDeadlines_mem_NP :
    parallelMachinesDeadlinesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARALLEL MACHINES WITH DEADLINES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PARALLEL MACHINE SCHEDULING WITH DEADLINES. -/
public theorem_wanted satDec_polyManyOneRed_parallelMachinesDeadlines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec parallelMachinesDeadlinesDec

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
