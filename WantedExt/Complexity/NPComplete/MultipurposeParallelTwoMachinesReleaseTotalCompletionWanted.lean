/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH RELEASE DATES, total completion time
(`PMPM2|rᵢ|ΣCᵢ`) is NP-complete

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (multi-purpose machines);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Parallel machine problems with
multi-purpose machines", which lists `PMPM2|r_i|ΣC_i` as minimal NP-hard in the strong sense
("Single-machine problem");
J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems",
Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (the
single-machine problem `1|r_j|ΣC_j`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength MPMWellFormed
  IsMPMJobShopSchedule)

/-!
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH RELEASE DATES, total completion time

INSTANCE: `m = 2` identical parallel machines; jobs `1, …, n`, each with a processing time
`pᵢ ∈ ℤ₀⁺`, a nonempty set `μᵢ ⊆ {M₁, M₂}` of eligible machines and a release date `rᵢ ∈ ℤ₀⁺`; and
an integer `K`. QUESTION: is there a schedule, every job on one machine of its set and starting no
earlier than its release date, whose total completion time `Σᵢ Cᵢ` is at most `K`, where `Cᵢ` is the
completion time of job `i`?

Brucker's multi-purpose machine model (*Scheduling Algorithms*, Chapter 10): every job `i` has a set
`μᵢ ⊆ {M₁, …, M_m}` and is processed by exactly one machine of `μᵢ`, each machine processing at most
one job at a time; with single-operation jobs and identical machines this is `PMPM`. An instance is
an MPM job-shop instance (`MPMJobShopInstance` and `MPMWellFormed` of
`MultiPurposeJobShopThreeJobsDefs`: the number `m = 2` of machines, numbered `1, 2`, the jobs as
lists of operations `(pᵢ, μᵢ)` with nonempty machine sets, and the bound `K`) in which every job has
exactly one operation, as in `MultipurposeParallelTwoMachinesUnitChainsMakespanWanted`
(`PMPM2|chains; pᵢ = 1|C_max`), together with the list of release dates, one per job. A schedule is
an MPM job-shop schedule (`IsMPMJobShopSchedule`: every job on a machine of `μᵢ` during
`[σᵢ, σᵢ + pᵢ)`, two jobs of positive length on the same machine do not overlap, and a job of length
`0` occupies no machine time) in which every job starts no earlier than its release date;
`Cᵢ = σᵢ + pᵢ`. Every job has exactly one operation, so the operations are the jobs. Integral start
times lose no generality, since the data are integers.

The single-machine problem `1|r_i|ΣC_i`, strongly NP-hard by Lenstra, Rinnooy Kan and Brucker
(1977), is the special case in which every `μᵢ` is `{M₁}`; Brucker and Knust list `PMPM2|r_i|ΣC_i`
as minimal NP-hard in the strong sense on that basis ("Single-machine problem"). Binary encoding of
all numbers. Membership in NP: the machines and start times are a certificate; every start time is
at most `Cᵢ ≤ Σᵢ Cᵢ ≤ K`, so the certificate has polynomial size.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in `MetaMathlibExt.ComplexityTheory.NP`, plus a
polynomial-time many-one reduction from every language in `NP` (`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: an MPM job-shop instance (machines, jobs as lists of operations `(pᵢ, μᵢ)`, the
bound `K`) and the release dates `rᵢ`, job `j` having the `j`-th listed release date. -/
abbrev MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance := MPMJobShopInstance × List ℕ

/-- Well-formedness of an instance: a well-formed MPM job-shop instance with `m = 2` machines in
which every job has exactly one operation, and one release date per job. -/
def WellFormed (i : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) : Prop :=
  MPMWellFormed 2 i.1 ∧ (∀ job ∈ i.1.2.1, job.length = 1) ∧ i.2.length = i.1.2.1.length

/-- Some MPM schedule of the jobs starts every job no earlier than its release date and has total
completion time `Σ (σ t + p_t)` at most `K`. -/
def MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible
    (i : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) : Prop :=
  ∃ a σ : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a σ ∧
    (∀ t, i.2.getD t.1 0 ≤ σ t) ∧ (∑ t, (σ t + opLength i.1 t)) ≤ i.1.2.2

open Classical in
/-- `PMPM2|rᵢ|ΣCᵢ` as a decision problem over bitstrings. -/
noncomputable def multipurposeParallelTwoMachinesReleaseTotalCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) x with
  | some i =>
    decide (WellFormed i ∧ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i)
  | none => false

/-- **MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted multipurposeParallelTwoMachinesReleaseTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Lenstra, Rinnooy Kan and Brucker (1977), `1|r_i|ΣC_i`); Brucker (2007), Chapter 10
(model). -/
public theorem_wanted satDec_polyManyOneRed_multipurposeParallelTwoMachinesReleaseTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesReleaseTotalCompletionDec

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
