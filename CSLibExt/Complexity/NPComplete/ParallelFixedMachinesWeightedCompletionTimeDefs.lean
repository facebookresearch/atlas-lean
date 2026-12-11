/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME: definitions

On a fixed number `m ≥ 2` of processors; in three-field notation, `Pm||Σw_iC_i`.

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeWanted` use, moved here
from that module so that their proofs can import them from `CSLibExt`.
`PreemptiveParallelFixedMachinesWeightedCompletionTimeDefs` builds on them.

NP-complete

For a fixed number `m ≥ 2` of processors: INSTANCE: a set `T` of tasks, for each task `t ∈ T` a
length `l(t) ∈ ℤ⁺` and a weight `w(t) ∈ ℤ⁺`, and a positive integer `K`. QUESTION: is there an
`m`-processor schedule `σ` for `T` such that the sum, over all `t ∈ T`, of `(σ(t) + l(t)) · w(t)`
is no more than `K`?

This is `Pm||Σw_iC_i`, the restriction of SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME
(`CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs`) to `m`
processors, one decision problem for each fixed `m`. The instance type, the parent
well-formedness condition and the question are that module's
(`SchedulingToMinimizeWeightedCompletionTime.SchedulingToMinimizeWeightedCompletionTimeInstance`,
`SchedulingToMinimizeWeightedCompletionTime.WellFormed`,
`SchedulingToMinimizeWeightedCompletionTime.SchedulingToMinimizeWeightedCompletionTimeFeasible`);
the restriction to the fixed `m` is added to `WellFormed`, so tasks are listed one per entry. For
`m = 2` this is `TwoProcessorWeightedCompletionTimeWanted`. Lenstra, Rinnooy Kan and Brucker
reduce PARTITION to the case `m = 2` (Theorem 3(b), after Bruno, Coffman and Sethi), and their
Theorem 1(c) reduces a problem on `m'` machines to the same problem on `m ≥ m'` machines. Binary
encoding of all numbers: for fixed `m` the problem is solvable in pseudo-polynomial time, so it
is NP-complete only in the ordinary sense.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X (Theorem 3(b) for `m = 2`, Theorem 1(c) for `m ≥ 2`);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS13], comment;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück
(`Pm||Σw_iC_i`, maximal pseudo-polynomially solvable; `P2||Σw_iC_i` NP-hard).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance
    SchedulingToMinimizeWeightedCompletionTimeFeasible)

/-- Well-formedness of an instance for the fixed number `m` of processors: it is a well-formed
SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME instance (`0 < m`, positive lengths and
weights, `0 < K`) with exactly `m` processors. -/
def WellFormed (m : ℕ) (i : SchedulingToMinimizeWeightedCompletionTimeInstance) : Prop :=
  SchedulingToMinimizeWeightedCompletionTime.WellFormed i ∧ i.1 = m

open Classical in
/-- `Pm||Σw_iC_i` for the fixed number `m` of processors, as a decision problem over
bitstrings. -/
noncomputable def parallelFixedMachinesWeightedCompletionTimeDec (m : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SchedulingToMinimizeWeightedCompletionTimeInstance) x with
  | some i => decide (WellFormed m i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
