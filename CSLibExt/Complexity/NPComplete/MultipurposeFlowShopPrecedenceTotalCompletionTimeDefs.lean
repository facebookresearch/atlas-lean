/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs

/-!
# MPM FLOW SHOP, PRECEDENCE, TOTAL COMPLETION TIME (FMPM|prec; p_ij = 1|ΣC_i): definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeWanted` use, moved
here from that module so that their proofs can import them from `CSLibExt`.

INSTANCE: machines `M_1, …, M_m`; an MPM flow shop with `r ≥ 1` stages and machine sets
`μ_1, …, μ_r ⊆ {M_1, …, M_m}`, pairwise different; jobs `J_1, …, J_n`, each consisting of `r`
operations `O_i1, …, O_ir` with processing times `p_ij = 1`; a precedence relation `→` on the
jobs given by an acyclic digraph; and a bound `K`. QUESTION: is there a feasible schedule with
total completion time `Σ_i C_i ≤ K`?

The MPM flow-shop model, its schedules and precedence constraints are those of
`FMPM|prec; p_ij = 1|C_max`
(`CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs`, which states
Brucker's model: `StagesWellFormed`, `PrecedenceWellFormed`, `IsPrecedenceSchedule`,
`completionTime`, reused here); only the objective differs. As there, the acyclic precedence
digraph is given by its transitive closure, the list of all pairs `(i, k)` with `i → k`, required
to be a strict partial order (`PrecedenceWellFormed`: Mathlib's `IsStrictOrder`); a digraph and its
closure admit the same schedules, since along `i → c → k` we get `C_i ≤ S_c < C_c ≤ S_k`. The
jobs are listed explicitly, one list `[p_i1, …, p_ir]` of processing times per job, each required
to be `1` (the convention of `PrecedenceConstrainedSchedulingWanted`, which lists unit task
lengths), so the input length grows with the number of jobs. Every stage machine set must be
nonempty: an operation "has to be processed by one machine in the set" (Brucker, Chapter 10).
Binary encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007): Section 1.3 (precedence
relations), Chapter 10 (the MPM flow-shop model) and Table 5.3 (`P|p_i = 1; prec|ΣC_i` is
NP-hard, Lenstra and Rinnooy Kan);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose
machines", which lists `FMPM|prec; p_ij = 1|ΣC_i` as strongly NP-hard with the attribution to
Lenstra and Rinnooy Kan (1978).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)

/-- An instance: the number of machines `m`, the stage machine sets `[μ_1, …, μ_r]`, one list
`[p_i1, …, p_ir]` of processing times per job (all `1`), the pairs `(i, k)` with `i → k`, and the
bound `K` on `Σ_i C_i`. -/
abbrev MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance :=
  ℕ × List (List ℕ) × List (List ℕ) × List (ℕ × ℕ) × ℕ

/-- The jobs of the instance, `Fin n` for `n` listed jobs. -/
abbrev Job (i : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) : Type :=
  Fin i.2.2.1.length

/-- The stages of the instance, `Fin r` for `r` machine sets. -/
abbrev Stage (i : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) : Type :=
  Fin i.2.1.length

/-- Well-formedness of an instance: the machine environment is well formed and every stage
machine set is nonempty, every job lists one processing time per stage and all of them are `1`,
and the listed pairs describe a precedence relation on the jobs. -/
def WellFormed (i : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) : Prop :=
  StagesWellFormed i.1 i.2.1 ∧ (∀ M ∈ i.2.1, M ≠ []) ∧
    (∀ job ∈ i.2.2.1, job.length = i.2.1.length ∧ ∀ p ∈ job, p = 1) ∧
    PrecedenceWellFormed i.2.2.1.length i.2.2.2.1

/-- Some MPM flow-shop schedule of the unit-time jobs obeys the precedence constraints and has
total completion time `Σ_i C_i` at most `K`. -/
def MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible
    (i : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) : Prop :=
  ∃ σ : Job i → Stage i → ℕ, ∃ a : Job i → Stage i → Fin i.1,
    IsPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a ∧
      ∑ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2

open Classical in
/-- `FMPM|prec; p_ij = 1|ΣC_i` as a decision problem over bitstrings. -/
noncomputable def multipurposeFlowShopPrecedenceTotalCompletionTimeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) x with
  | some i => decide (WellFormed i ∧ MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime
