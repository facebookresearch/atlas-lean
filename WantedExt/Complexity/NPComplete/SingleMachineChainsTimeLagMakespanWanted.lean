/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE SCHEDULING WITH TIME LAGS `1|chains(l)|Cmax` is NP-complete

Source:
E. D. Wikum, D. C. Llewellyn, and G. L. Nemhauser, "One-machine generalized precedence
constrained scheduling problems", Operations Research Letters 16(2) (1994), 87-99,
doi:10.1016/0167-6377(94)90064-7; recorded as strongly NP-hard in P. Brucker and S. Knust,
*Complexity results for scheduling problems*, class "Single machine problems with non-negative
time-lags" (University of Osnabrück), minimal NP-hard problem `1|chains(l)|Cmax`.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

/-!
# SINGLE-MACHINE SCHEDULING WITH TIME LAGS `1|chains(l)|Cmax` is NP-complete

INSTANCE: one machine that processes at most one job at a time; jobs `1, …, n` with nonnegative
integer processing times `p_i`; a precedence relation consisting of disjoint chains (each job has
at most one immediate predecessor and at most one immediate successor), every precedence pair
`i → j` carrying the same finish-start time lag `l`, i.e. `S_j ≥ C_i + l`; and an integer bound
`K`.
QUESTION: is there a feasible schedule with makespan `max_i C_i ≤ K`, where `S_i` is the start
and `C_i = S_i + p_i` the completion time of job `i`?

Jobs are the indices `0, …, n - 1` of the list of processing times. The chains are lists of job
indices; consecutive jobs in a chain are an immediate predecessor and successor. No job is in two
chains or twice in a chain, so each job has at most one immediate predecessor and one immediate
successor; jobs in no chain are unconstrained. Jobs are not preempted; a schedule gives every job
a start time `S j ≥ 0`, and two jobs never overlap: one completes before the other starts. Numbers
are in binary; Brucker and Knust list the problem as NP-hard in the strong sense.

In Brucker and Knust's notation the lag annotation distinguishes three cases: `(l)` is one lag
`l` shared by all precedence pairs, `(l_ij)` allows a different lag on each pair, and `(1)` is the
unit lag. Their table for single machine problems with non-negative time lags lists
`1|chains(l)|Cmax` (Wikum et al. 1994) as minimal NP-hard next to `1|chains(l_ij); p_i = 1|Cmax`
(Yu 1996) and `1|prec(l); p_i = 1|Cmax` (Leung et al. 1984), and lists `1|chains(l); p_i = p|Cmax`
and `1|prec(1)|Cmax` as polynomially solvable; the problem here is the common-lag case `(l)`, as in
the campaign record.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **`1|chains(l)|Cmax` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted singleMachineChainsTimeLagMakespan_mem_NP :
    singleMachineChainsTimeLagMakespanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to `1|chains(l)|Cmax`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Wikum, Llewellyn, and Nemhauser (1994); Brucker and Knust.
-/
public theorem_wanted satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleMachineChainsTimeLagMakespanDec

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
