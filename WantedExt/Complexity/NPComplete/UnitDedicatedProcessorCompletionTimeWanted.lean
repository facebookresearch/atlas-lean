/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEDICATED-PROCESSOR TOTAL COMPLETION TIME (P|fixⱼ, pⱼ = 1|∑ Cⱼ) is NP-complete

Source:
J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
doi:10.1016/0166-218X(94)90012-4, Theorem 3.5 (`P|fixⱼ, pⱼ = 1|∑ Cⱼ` is NP-hard in the strong
sense);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Multiprocessor task problems with
dedicated processors", which lists the problem as minimal NP-hard with this attribution.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

open UnitDedicatedProcessorMakespan (UnitDedicatedProcessorInstance WellFormed)

/-!
# DEDICATED-PROCESSOR TOTAL COMPLETION TIME (P|fixⱼ, pⱼ = 1|∑ Cⱼ) is NP-complete

INSTANCE: `m` processors (`m` part of the input), each processing at most one task at a time,
and tasks `1, …, n`, each with processing time `pⱼ = 1` and a prespecified set `fixⱼ` of
processors, all of which it requires simultaneously during its processing (so two tasks whose
sets intersect cannot overlap in time); a positive integer `K`. QUESTION: is there a feasible
schedule with total completion time `∑ⱼ Cⱼ ≤ K`, where `Cⱼ` is the completion time of task `j`?

The instance and its well-formedness are those of `UnitDedicatedProcessorMakespanWanted`
(`UnitDedicatedProcessorMakespan.UnitDedicatedProcessorInstance`,
`UnitDedicatedProcessorMakespan.WellFormed`: processors `0, …, m - 1`, nonempty processor sets
without repetitions, `0 < K`). A schedule gives each task a start time `s j ∈ ℕ` and the
completion time `Cⱼ = s j + 1`, and two different tasks with a common processor are processed
in disjoint time intervals, as in that module; only the objective differs. Integral start times
lose no generality for unit-time tasks without release dates. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- There are start times `s` with total completion time `∑ⱼ (s j + 1)` at most `K` such that
any two different tasks with a common processor are processed in disjoint unit time
intervals. -/
def UnitDedicatedProcessorCompletionTimeFeasible (i : UnitDedicatedProcessorInstance) : Prop :=
  ∃ s : Fin i.2.1.length → ℕ, ∑ j, (s j + 1) ≤ i.2.2 ∧
    ∀ j j', j ≠ j' → (∃ k ∈ i.2.1.get j, k ∈ i.2.1.get j') →
      s j + 1 ≤ s j' ∨ s j' + 1 ≤ s j

open Classical in
/-- `P|fixⱼ, pⱼ = 1|∑ Cⱼ` as a decision problem over bitstrings. -/
noncomputable def unitDedicatedProcessorCompletionTimeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnitDedicatedProcessorInstance) x with
  | some i => decide (WellFormed i ∧ UnitDedicatedProcessorCompletionTimeFeasible i)
  | none => false

/-- **UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑
Cⱼ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted unitDedicatedProcessorCompletionTime_mem_NP :
    unitDedicatedProcessorCompletionTimeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound
(`P|fixⱼ, pⱼ = 1|∑ Cⱼ`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 3.5. -/
public theorem_wanted satDec_polyManyOneRed_unitDedicatedProcessorCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitDedicatedProcessorCompletionTimeDec

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime
