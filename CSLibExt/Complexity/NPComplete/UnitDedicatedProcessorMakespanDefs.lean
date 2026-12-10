/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# UNIT-TIME DEDICATED-PROCESSOR SCHEDULING, MAKESPAN (P|fixⱼ, pⱼ = 1|C_max): definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.
`TwoProcessorUnitDedicatedChainsMakespanDefs` and `UnitDedicatedProcessorCompletionTimeDefs` build
on them.

INSTANCE: `m` processors (`m` part of the input), each processing at most one task at a time,
and tasks `1, …, n`, each with processing time `pⱼ = 1` and a prespecified set `fixⱼ` of
processors, all of which it requires simultaneously during its processing (so two tasks whose
sets intersect cannot overlap in time); a positive integer `K`. QUESTION: is there a feasible
schedule with makespan `max_j Cⱼ ≤ K`, where `Cⱼ` is the completion time of task `j`?

The processors are `0, …, m - 1` and each set `fixⱼ` is a nonempty list of processors without
repetitions. A schedule gives each task a start time `s j ∈ ℕ` and the completion time
`Cⱼ = s j + 1`; two different tasks with a common processor are processed in disjoint time
intervals, as in `ThreeDedicatedProcessorSchedulingWanted` (the problem with three processors
and arbitrary lengths). Integral start times lose no generality for unit-time tasks without
release dates. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
doi:10.1016/0166-218X(94)90012-4, Theorem 2.5 (deciding whether an instance of
`P|fixⱼ, pⱼ = 1|C_max` has a schedule of length at most 3 is NP-hard in the strong sense);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Multiprocessor task problems with
dedicated processors", which lists the problem as minimal NP-hard with this attribution.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

/-- An instance: the number `m` of processors, the processor sets `fixⱼ` of the tasks, and the
bound `K`. -/
abbrev UnitDedicatedProcessorInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: there is at least one processor (`0 < m`); every task has a
nonempty set of processors, listed without repetitions, all below `m`; and `0 < K`. -/
def WellFormed (i : UnitDedicatedProcessorInstance) : Prop :=
  0 < i.1 ∧ (∀ f ∈ i.2.1, f ≠ [] ∧ f.Nodup ∧ ∀ k ∈ f, k < i.1) ∧ 0 < i.2.2

/-- There are start times `s` with makespan at most `K` (every `s j + 1 ≤ K`) such that any two
different tasks with a common processor are processed in disjoint unit time intervals. -/
def UnitDedicatedProcessorMakespanFeasible (i : UnitDedicatedProcessorInstance) : Prop :=
  ∃ s : Fin i.2.1.length → ℕ, (∀ j, s j + 1 ≤ i.2.2) ∧
    ∀ j j', j ≠ j' → (∃ k ∈ i.2.1.get j, k ∈ i.2.1.get j') →
      s j + 1 ≤ s j' ∨ s j' + 1 ≤ s j

open Classical in
/-- `P|fixⱼ, pⱼ = 1|C_max` as a decision problem over bitstrings. -/
noncomputable def unitDedicatedProcessorMakespanDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnitDedicatedProcessorInstance) x with
  | some i => decide (WellFormed i ∧ UnitDedicatedProcessorMakespanFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
