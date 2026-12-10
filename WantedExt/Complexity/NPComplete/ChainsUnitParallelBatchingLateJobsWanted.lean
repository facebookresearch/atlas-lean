/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` is NP-complete

Source:
P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and
S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54,
doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (the parallel batching model);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel batching problems"
(`1|chains;p_i=1;p-batch;b<n|ΣU_i`, minimal NP-hard in the strong sense,
by reduction from the single machine problem `1|chains;p_i=1|ΣU_i`);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single
machine", European Journal of Operational Research 4 (1980), 270-275,
doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, p_j = 1|ΣU_j`; Garey and Johnson,
[SS2], comment).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs

/-!
# PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` is NP-complete

INSTANCE: `n` jobs, each with unit processing time `p_i = 1` and a due date `d_i`, to be
processed in batches on a single machine; a batch capacity `b ∈ ℤ⁺` with `b < n`; a precedence
relation on the jobs consisting of chains (every job has at most one immediate predecessor and
at most one immediate successor): if `i` precedes `j`, then `j` cannot start before `i` is
completed; and a bound `K`. QUESTION: is there a feasible schedule with at most `K` late jobs
(`ΣU_i ≤ K`, where job `i` is late when its completion time `C_i` exceeds `d_i`)?

Parallel batching (Brucker et al. 1998; Brucker and Knust): the jobs are processed on a single
machine in batches of at most `b` jobs, one batch after another; all jobs of a batch start and
complete at the same time, and the processing time of a batch is the largest processing time of
its jobs, here `1`. A schedule is given by the start time `σ(t)` of the batch of each job `t`:
the jobs with the same start time form one batch, which occupies `[σ(t), σ(t) + 1)`, so batches
with different integral start times do not overlap, and a batch holds at most `b` jobs. For a
fixed sequence of batches the earliest start times are integral and no later than any other
start times, so integral start times lose no generality. The bounded case `b < n` (`n` jobs) is
part of the instance class.

The instance extends that of SEQUENCING TO MINIMIZE TARDY TASKS with unit lengths and chains
(`TardyTasksUnitChainsDefs`, the case of a single job per time slot, `b = 1`) by the batch
capacity `b`; that module's due dates, precedence relation (the listed pairs `(t, t')` with `t`
preceding `t'`) and well-formedness (positive due dates, `0 < K ≤ n` as in Garey and Johnson's
[SS2], a strict partial order consisting of chains) are reused unchanged, and `WellFormed` adds
`0 < b < n`. Binary encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted chainsUnitParallelBatchingLateJobs_mem_NP :
    chainsUnitParallelBatchingLateJobsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per Brucker and Knust, *Complexity results for scheduling
problems*, class "Parallel batching problems",
$1|\mathrm{chains}; p_i = 1; \text{p-batch}; b \lt n|\sum U_i$ is NP-hard in the strong sense via
the single machine problem $1|\mathrm{chains}; p_i = 1|\sum U_i$, which their single machine class
lists as strongly NP-hard citing Lenstra and Rinnooy Kan (1980). -/
public theorem_wanted satDec_polyManyOneRed_chainsUnitParallelBatchingLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitParallelBatchingLateJobsDec

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs
