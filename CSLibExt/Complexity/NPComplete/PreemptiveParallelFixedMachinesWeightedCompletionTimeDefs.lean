/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeDefs
public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeDefs

/-!
# PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME: definitions

On a fixed number `m ≥ 2` of processors; in three-field notation, `Pm|pmtn|Σw_iC_i`.

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeWanted` use,
moved here from that module so that their proofs can import them from `CSLibExt`.

is NP-complete

For a fixed number `m ≥ 2` of processors: INSTANCE: a set `T` of tasks, for each task `t ∈ T` a
length `l(t) ∈ ℤ⁺` and a weight `w(t) ∈ ℤ⁺`, and a positive integer `K`. QUESTION: is there an
`m`-processor preemptive schedule for `T` such that the sum, over all `t ∈ T`, of the completion
time of `t` times `w(t)` is no more than `K`?

This is `Pm|pmtn|Σw_iC_i`, the restriction of PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED
COMPLETION TIME (`CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeDefs`) to `m`
processors, one decision problem for each fixed `m`. The instance type and the question
(preemptive schedules as lists of pieces per task) are that module's, and the well-formedness
condition is `ParallelFixedMachinesWeightedCompletionTime.WellFormed m` of the nonpreemptive
`Pm||Σw_iC_i` (`ParallelFixedMachinesWeightedCompletionTimeDefs`): a well-formed SCHEDULING TO
MINIMIZE WEIGHTED COMPLETION TIME instance (`0 < m`, positive lengths and weights, `0 < K`) with
exactly `m` processors, tasks listed one per entry. McNaughton proves that on identical
processors preemption does not decrease the weighted sum of completion times, so a preemptive
schedule meeting `K` exists exactly when a nonpreemptive one does, and the problem is equivalent
to `Pm||Σw_iC_i`; for that problem Lenstra, Rinnooy Kan and Brucker reduce PARTITION to the case
`m = 2` (Theorem 3(b)), and their Theorem 1(c) reduces a problem on `m'` machines to the same
problem on `m ≥ m'` machines.
Membership in NP follows from the same equivalence: the certificate is a nonpreemptive schedule
(one piece per task), with start times at most `K`. Binary encoding of all numbers: for fixed
`m` the problem is solvable in pseudo-polynomial time, so it is NP-complete only in the ordinary
sense.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
R. McNaughton, "Scheduling with deadlines and loss functions", Management Science 6 (1959),
1-12, doi:10.1287/mnsc.6.1.1;
J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X (Theorem 3(b) for `m = 2`, Theorem 1(c) for `m ≥ 2`);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS13], comment;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück
(`Pm|pmtn|Σw_iC_i`, maximal pseudo-polynomially solvable, citing McNaughton 1959).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance)
open PreemptiveWeightedCompletionTime (PreemptiveWeightedCompletionTimeFeasible)
open ParallelFixedMachinesWeightedCompletionTime (WellFormed)

open Classical in
/-- `Pm|pmtn|Σw_iC_i` for the fixed number `m` of processors, as a decision problem over
bitstrings. -/
noncomputable def preemptiveParallelFixedMachinesWeightedCompletionTimeDec (m : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SchedulingToMinimizeWeightedCompletionTimeInstance) x with
  | some i => decide (WellFormed m i ∧ PreemptiveWeightedCompletionTimeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime
