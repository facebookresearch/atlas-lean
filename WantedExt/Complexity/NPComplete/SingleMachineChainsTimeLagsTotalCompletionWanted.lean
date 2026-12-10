/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME is NP-complete

Source:
P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück
(online tables), class "Single machine problems with non-negative time-lags" (lists
`1|chains(l)|ΣCᵢ` as minimal strongly NP-hard, citing Brucker and Knust (1999)).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

/-!
# SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME is NP-complete

INSTANCE: a single machine that processes at most one job at a time; jobs with processing times
`pⱼ ∈ ℤ₀⁺`, partitioned into chains (each job has at most one immediate predecessor and at most
one immediate successor); a time lag `l ∈ ℤ₀⁺`; and a bound `K ∈ ℤ₀⁺`. Whenever job `i` is the
immediate predecessor of job `j` in a chain, `j` may start only `l` time units after `i` is
finished: `Sⱼ ≥ Cᵢ + l` (a positive finish-start time lag). QUESTION: is there a feasible
schedule whose total completion time `Σⱼ Cⱼ` is at most `K`?

This is the decision version of `1|chains(l)|ΣCᵢ`. The chains are listed, each as the list of
processing times of its jobs in chain order; a chain of one job is an unconstrained job.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted singleMachineChainsTimeLagsTotalCompletion_mem_NP :
    singleMachineChainsTimeLagsTotalCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust (classification
tables). -/
public theorem_wanted satDec_polyManyOneRed_singleMachineChainsTimeLagsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleMachineChainsTimeLagsTotalCompletionDec

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
