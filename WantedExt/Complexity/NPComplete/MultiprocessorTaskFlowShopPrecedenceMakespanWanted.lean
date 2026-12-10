/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPT FLOW SHOP WITH PRECEDENCE AND UNIT TIMES (FMPT|prec; p_ij = 1|C_max) is NP-complete

Source:
P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 11 (shop problems with
multiprocessor tasks: the MPT flow-shop model) and Section 1.3 (precedence relations);
V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in
scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor
tasks", which lists `FMPT|prec; p_ij = 1|C_max` as minimal NP-hard in the strong sense with the
attribution to Timkovsky (2003).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)

/-!
# MPT FLOW SHOP WITH PRECEDENCE AND UNIT TIMES (FMPT|prec; p_ij = 1|C_max) is NP-complete

INSTANCE: machines `M_1, …, M_m`; a flow shop with multiprocessor tasks (MPT) with `r ≥ 1`
stages and machine sets `μ_1, …, μ_r ⊆ {M_1, …, M_m}`, pairwise different; jobs `1, …, n`, each
consisting of `r` operations `O_i1, …, O_ir` with processing times `p_ij = 1`, where `O_ij`
requires every machine of `μ_j` during its processing and `O_i,j+1` cannot start before `O_ij`
is completed; a precedence relation `→` on the jobs given by an acyclic digraph; and a bound
`K`. Operations requiring a common machine cannot be processed simultaneously. QUESTION: is
there a feasible schedule with makespan `max_i C_i ≤ K`, where `C_i` is the completion time of
job `i` (that of its last operation)?

The MPT model is Brucker's (*Scheduling Algorithms*, 4th ed., Chapter 11). In the general shop
with multiprocessor tasks every task `O_ij` has a processing time `p_ij` and a processor set
`μ_ij ⊆ {M_1, …, M_m}`, all of whose processors it occupies while it is processed, and tasks
needing a common processor cannot run at the same time. The job shop with MPT is the case where
every job is a chain of tasks; the flow shop with MPT is the job-shop case where every job has
the same number `r` of tasks (stages) and the processor set depends only on the stage,
`μ_ij = μ_j`, with pairwise different `μ_j`. Precedence (`prec`, Section 1.3): `i → k` means
that job `i` must be completed before job `k` starts, for an arbitrary acyclic digraph. The
classical flow shop `F|p_ij = 1; prec|C_max` is the case `r = m`, `μ_j = {M_j}`.

Encoding. Machines are `0, …, m - 1`, stages `Fin r`, jobs `Fin n` for `n` listed jobs. Each job
is listed with its processing times `(p_i1, …, p_ir)`, all equal to `1`, so the jobs are given
one by one (`UnitJobs`). The stage machine sets and the well-formedness of the stages
(`StagesWellFormed`: at least one stage, machine indices below `m`, pairwise different sets
compared as `Finset`s) and the completion time `completionTime` (the latest completion of a
job's operations) are those of the MPM flow-shop module
`MultipurposeFlowShopPrecedenceMakespanDefs`; the unit-job condition `UnitJobs`, the arc
relation `Prec` (job `i` precedes job `k` when the arc `(i, k)` is listed) and the acyclicity
condition `PrecWellFormed` (every arc names two jobs and no job precedes itself through a chain
of arcs, `Relation.TransGen`) are those of the classical unit-time flow-shop module
`UnitFlowShopPrecedenceMakespanDefs` (`F|p_ij = 1; prec|C_max`). The precedence digraph may be
any acyclic digraph; arcs implied by transitivity may be listed or omitted, since a job completes
after it starts. Operation `(i, s)`
gets a start time `σ i s` and occupies the half-open interval `[σ i s, σ i s + p_is)` on every
machine of `μ_s`. A machine set may be empty, as `μ_j ⊆ {M_1, …, M_m}` allows; operations of
such a stage conflict with no operation. With integer data, integer start times lose no
generality. Binary encoding of all numbers (the problem is NP-complete in the strong sense).

`IsMPTFlowShopSchedule` takes arbitrary processing times, and `IsMPTPrecedenceSchedule` takes
the instance data as arguments, so that the other MPT flow-shop problems of Brucker and Knust's
class can state their questions with them.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **`FMPT|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP :
    multiprocessorTaskFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to `FMPT|prec; p_ij = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2004), Chapter 11; Timkovsky (2003); Brucker and
Knust, *Complexity results for scheduling problems*. -/
public theorem_wanted satDec_polyManyOneRed_multiprocessorTaskFlowShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskFlowShopPrecedenceMakespanDec

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
