/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (1|p-batch;b<n|L_max) is NP-complete

Source:
P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and
S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54,
doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (`1|p-batch;b<n|L_max` strongly
NP-hard, even for `b = 2`);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `bat_p` (parallel
batching), entry `1|p-batch;b<n|L_max`: minimal NP-hard in the strong sense.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc IsBatchSequence completion)

/-!
# BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (1|p-batch;b<n|L_max) is NP-complete

INSTANCE: a batch capacity `b ∈ ℤ⁺`; jobs `1, …, n` with `b < n`, each with a processing time
`p_j ∈ ℤ⁺` and a due date `d_j ∈ ℤ₀⁺`; and a bound `K ∈ ℤ₀⁺`.
QUESTION: is there a parallel-batching schedule on one machine, with at most `b` jobs in every
batch, whose maximum lateness `max_j (C_j - d_j)` is at most `K`, where `C_j` is the completion
time of job `j`?

Parallel batching is as in `BoundedParallelBatchingReleaseCompletionWanted`
(`1|p-batch;r_i;b<n|ΣC_i`): the jobs are partitioned into batches of at most `b` jobs processed
one after another; all jobs of a batch start together and complete together, and the processing
time of a batch is the largest processing time of its jobs. That module's instance type (the
capacity `b`, one pair per job, the bound `K`), job count `numJobs`, processing times `proc`,
batch sequence `IsBatchSequence` (job `j` in batch `B j`, batch `k` started at `S k`) and job
completion times `completion` are reused; here the second entry of each job's pair is its due
date `d_j` (`dueDate`), and there are no release dates. The maximum lateness is at most `K`
exactly when `C_j ≤ d_j + K` for every job. Due dates and the bound are nonnegative integers: an
instance with integer due dates and bound has the same answer as the one with due dates
`d_j + K` and bound `0` when every `d_j + K` is nonnegative, and is a no-instance otherwise
(every `C_j` is positive). Processing times are positive and `b < n`, as in that module.

Brucker et al. (1998) prove the problem strongly NP-hard, even for `b = 2`; Brucker and Knust
list it as minimal NP-hard in the strong sense. Membership in NP: the batch assignment and the
start times form a certificate, and the earliest start times are at most `∑_j p_j`. Binary
encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- The due date `d_j` of job `j`: the second entry of its pair. -/
def dueDate (i : BoundedParallelBatchingReleaseCompletionInstance) (j : Fin (numJobs i)) : ℕ :=
  (i.2.1.get j).2

/-- Well-formedness of an instance: the batch capacity `b` is positive and less than the number
`n` of jobs, and every processing time is positive. -/
def WellFormed (i : BoundedParallelBatchingReleaseCompletionInstance) : Prop :=
  0 < i.1 ∧ i.1 < numJobs i ∧ ∀ job ∈ i.2.1, 0 < job.1

/-- Some parallel-batching schedule has at most `b` jobs in every batch and completes every job
`j` by `d_j + K`, i.e. has maximum lateness at most `K`. -/
def BoundedParallelBatchingMaxLatenessFeasible
    (i : BoundedParallelBatchingReleaseCompletionInstance) : Prop :=
  ∃ (B : Fin (numJobs i) → ℕ) (S : ℕ → ℕ), IsBatchSequence (proc i) B S ∧
    (∀ k, (Finset.univ.filter (fun j => B j = k)).card ≤ i.1) ∧
    ∀ j, completion (proc i) B S j ≤ dueDate i j + i.2.2

open Classical in
/-- BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS as a decision problem over bitstrings. -/
noncomputable def boundedParallelBatchingMaxLatenessDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BoundedParallelBatchingReleaseCompletionInstance) x with
  | some i => decide (WellFormed i ∧ BoundedParallelBatchingMaxLatenessFeasible i)
  | none => false

/-- **BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted boundedParallelBatchingMaxLateness_mem_NP :
    boundedParallelBatchingMaxLatenessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem_wanted satDec_polyManyOneRed_boundedParallelBatchingMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedParallelBatchingMaxLatenessDec

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
