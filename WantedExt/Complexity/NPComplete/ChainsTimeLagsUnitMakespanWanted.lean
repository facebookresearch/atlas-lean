/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times is NP-complete

Source:
W. Yu, H. Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with
delays and unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348,
doi:10.1023/B:JOSH.0000036858.59787.c2, Theorem 24;
W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness
problem*, PhD thesis, Technische Universiteit Eindhoven (1996);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (single machine problems with
non-negative time-lags: `1|chains(lᵢⱼ); pᵢ = 1|C_max`, minimal NP-hard in the strong sense,
Yu (1996), Yu et al. (2004)).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Relation
public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

/-!
# SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times is NP-complete

INSTANCE: jobs `1, …, n` to be processed on a single machine that executes at most one job at a
time, each with processing time `pᵢ = 1`; finish-start time lags on certain pairs `(i, j)` of
jobs, a nonnegative integer `lᵢⱼ` on each pair, requiring `Cᵢ + lᵢⱼ ≤ Sⱼ` for the completion
time `Cᵢ` of `i` and the starting time `Sⱼ` of `j`, where the pairs form chains (each job is the
first job of at most one pair and the second job of at most one pair, and the pairs have no
cycle); and a bound `K`. QUESTION: is there a schedule satisfying all time lags whose makespan
`max Cᵢ` is at most `K`?

This is `1|chains(lᵢⱼ); pᵢ = 1|C_max` in Brucker and Knust's classification. NP-hardness: Yu,
Hoogeveen and Lenstra (2004), Theorem 24, prove that minimizing the makespan on a single
machine with two unit-time operations per job and arbitrary intermediate delays is strongly
NP-hard; that problem is the special case in which every chain consists of exactly two jobs
(the two operations of a job, with the job's delay as the time lag). Membership in NP holds
because start times below `K`, one per listed job, are a certificate of polynomial size.

The jobs are listed explicitly, one processing time per job (so the input length is at least
the number of jobs), and are `Fin n` for `n` listed processing times; `WellFormed` requires
every processing time to be `1`. The pairs are given as a list of triples `(i, j, lᵢⱼ)`; "each
job is the first job of at most one pair and the second job of at most one pair" says that no
job is listed twice as a first component and none twice as a second component, and acyclicity
says that the transitive closure (Mathlib's `Relation.TransGen`) of the pair relation is
irreflexive. A schedule is a one-processor schedule `σ` of start times in the sense of Garey and
Johnson's
[SS1] (`IsOneProcessorSchedule`, reused from `SequencingToMinimizeWeightedTardinessDefs`);
job `i` completes at `Cᵢ = σ(i) + pᵢ = σ(i) + 1`. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the processing times `p₀, …, pₙ₋₁` (one per job), the list of triples
`(i, j, lᵢⱼ)` of time-lagged pairs, and the bound `K`. -/
abbrev ChainsTimeLagsUnitMakespanInstance := List ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The jobs of the instance, `Fin n` for `n` listed processing times. -/
abbrev Job (i : ChainsTimeLagsUnitMakespanInstance) : Type := Fin i.1.length

/-- The processing time `pⱼ` of job `j`. -/
def processingTime (i : ChainsTimeLagsUnitMakespanInstance) (j : Job i) : ℕ :=
  i.1.get j

/-- The pair relation: some triple `(j, k, l)` is listed. -/
def Arc (i : ChainsTimeLagsUnitMakespanInstance) (j k : Job i) : Prop :=
  ∃ l, ((j : ℕ), (k : ℕ), l) ∈ i.2.1

/-- Well-formedness of an instance: every processing time is `1`, every listed pair joins two
jobs, no job is the first job of two listed pairs, no job is the second job of two listed pairs,
and the pairs have no cycle. -/
def WellFormed (i : ChainsTimeLagsUnitMakespanInstance) : Prop :=
  (∀ p ∈ i.1, p = 1) ∧ (∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2.1 < i.1.length) ∧
    (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map fun a => a.2.1).Nodup ∧
    ∀ j, ¬ Relation.TransGen (Arc i) j j

/-- Some one-processor schedule `σ` satisfies every time lag, `σ(j) + pⱼ + l ≤ σ(k)` for each
listed triple `(j, k, l)`, and has makespan `max (σ(j) + pⱼ)` at most `K`. -/
def ChainsTimeLagsUnitMakespanFeasible (i : ChainsTimeLagsUnitMakespanInstance) : Prop :=
  ∃ σ : Job i → ℕ, IsOneProcessorSchedule (processingTime i) σ ∧
    (∀ j k : Job i, ∀ l, ((j : ℕ), (k : ℕ), l) ∈ i.2.1 → σ j + processingTime i j + l ≤ σ k) ∧
    ∀ j, σ j + processingTime i j ≤ i.2.2

open Classical in
/-- SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times as a decision
problem over bitstrings. -/
noncomputable def chainsTimeLagsUnitMakespanDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ChainsTimeLagsUnitMakespanInstance) x with
  | some i => decide (WellFormed i ∧ ChainsTimeLagsUnitMakespanFeasible i)
  | none => false

/-- **SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted chainsTimeLagsUnitMakespan_mem_NP :
    chainsTimeLagsUnitMakespanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu, Hoogeveen and Lenstra (2004), Theorem 24 (NP-hardness,
chains of two jobs); Yu (1996). -/
public theorem_wanted satDec_polyManyOneRed_chainsTimeLagsUnitMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsTimeLagsUnitMakespanDec

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
