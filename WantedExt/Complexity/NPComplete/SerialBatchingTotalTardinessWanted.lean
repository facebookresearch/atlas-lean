/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SERIAL-BATCHING TOTAL TARDINESS (1|s-batch|ΣT_i) is NP-complete

Source:
P. Baptiste and A. Jouglet, "On minimizing total tardiness in a serial batching problem", RAIRO
Operations Research 35(1) (2001), 107-115, doi:10.1051/ro:2001105 (the problem and its model;
"This problem 1|s-batch|ΣT_i is known to be NP-Hard in the ordinary sense", citing Du and Leung);
J. Du and J. Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard", Mathematics of
Operations Research 15(3) (1990), 483-495, doi:10.1287/moor.15.3.483.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

/-!
# SERIAL-BATCHING TOTAL TARDINESS (1|s-batch|ΣT_i) is NP-complete

INSTANCE: jobs `1, …, n` with processing times `p_j` and due dates `d_j` (natural numbers), a setup
time `s`, and a bound `K`.
QUESTION: is there a serial-batching schedule on one machine whose total tardiness
`∑_j max(0, C_j - d_j)` is at most `K`, where `C_j` is the completion time of job `j`?

Serial batching (Baptiste and Jouglet 2001; Brucker and Knust's class `s-batch`): the jobs are
partitioned into batches processed one after another on the machine; a constant setup time `s`
precedes every batch; the length of a batch is the sum of the processing times of its jobs; all
jobs of a batch start together, when the batch's processing starts, and complete together, when
it completes. A schedule puts job `j` into batch `b j` and starts the setup of batch `k` at time
`S k`: batch `k` is set up during `[S k, S k + s)` and processes its jobs during
`[S k + s, S k + s + p(batch k))`, and a batch with a larger index starts only after every
nonempty batch with a smaller index has completed. Empty batch indices play no role. The setup
time is a positive natural number.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`; numbers are in binary encoding.
Undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SERIAL-BATCHING TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted serialBatchingTotalTardiness_mem_NP :
    serialBatchingTotalTardinessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SERIAL-BATCHING TOTAL TARDINESS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Baptiste and Jouglet (2001); Du and Leung (1990). -/
public theorem_wanted satDec_polyManyOneRed_serialBatchingTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serialBatchingTotalTardinessDec

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
