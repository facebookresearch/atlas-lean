/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARALLEL MACHINES WITH IN-TREE AND RELEASE DATES (P|intree; r_i; p_i = 1|C_max) is NP-complete

Source:
P. Brucker, M. R. Garey and D. S. Johnson, "Scheduling equal-length tasks under treelike
precedence constraints to minimize maximum lateness", Mathematics of Operations Research 2(3)
(1977), 275-284, doi:10.1287/moor.2.3.275;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Parallel machine problems without
preemption", which lists `P|intree; r_i; p_i = 1|C_max` as minimal NP-hard in the strong sense
with the attribution to Brucker, Garey and Johnson (1977);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation) and
Section 5.2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForestsWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespan

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance Task taskLength
  Prec running)
open PrecedenceConstrainedSchedulingOpposingForests (ImmediatePredecessor)

/-!
# PARALLEL MACHINES WITH IN-TREE AND RELEASE DATES (P|intree; r_i; p_i = 1|C_max) is NP-complete

INSTANCE: `m ≥ 1` identical parallel machines; jobs `1, …, n`, each with processing time
`p_i = 1` and a release date `r_i ∈ ℤ₀⁺`; an in-tree precedence relation `→` on the jobs (no job
has more than one immediate successor); and a bound `K`. QUESTION: is there a feasible schedule
with makespan `max_i C_i ≤ K`? In a feasible schedule each machine processes at most one job at
a time, job `i` starts no earlier than `r_i`, and `i → j` means that `j` cannot start before `i`
is completed.

NP-hardness: Brucker, Garey and Johnson (1977) prove that scheduling unit tasks on `m`
processors under an out-tree partial order (no task has more than one immediate predecessor)
to meet individual deadlines is NP-complete (Garey and Johnson, [SS11], comment). Reversing time
(`σ'(t) = K - 1 - σ(t)`, `r_t = K - d_t`) turns that problem into this one, and Brucker and
Knust record `P|intree; r_i; p_i = 1|C_max` as minimal NP-hard in the strong sense with the
attribution to Brucker, Garey and Johnson (1977). NP membership: a schedule is given by integer
start times, each below `K` in a yes-instance, a certificate of polynomial size in the binary
input that is checked in polynomial time.

Encoding. The machine environment, jobs and precedence relation are a PRECEDENCE CONSTRAINED
SCHEDULING instance (`P|prec; p_i = 1|C_max`, Garey and Johnson [SS9],
`PrecedenceConstrainedSchedulingWanted`): the processing times (job `t` is the `t`-th entry, all
`1`, so the jobs are listed one by one), the number `m > 0` of machines, the pairs `(t, t')` with
`t → t'` in the transitive closure, required to form a strict order, and the bound `K` (that
module's deadline `D`, which its well-formedness asks to be positive; with `K = 0` only the
instance without jobs would be a yes-instance). The schedule conditions (`running`: at most `m`
jobs in process at each time; precedence; completion by `K`) are those of that module, plus the
release dates, listed one per job. The in-tree condition says that no job has more than one
immediate successor (`ImmediatePredecessor`, from
`PrecedenceConstrainedSchedulingOpposingForestsWanted`), as in Garey and Johnson's [SS11]
comment and Brucker, Garey and Johnson (1977); a forest of in-trees is allowed. With integer
data, integer start times lose no generality. Binary encoding of all numbers (the problem is
NP-hard in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: a PRECEDENCE CONSTRAINED SCHEDULING instance (processing times, all `1`; the
number `m` of machines; the pairs `(t, t')` with `t → t'`; the bound `K`) and the release dates,
job `t` having the `t`-th listed release date `r_t`. -/
abbrev ParallelMachinesInTreeReleaseMakespanInstance :=
  PrecedenceConstrainedSchedulingInstance × List ℕ

/-- The release date `r_t` of job `t`. -/
def releaseDate (i : ParallelMachinesInTreeReleaseMakespanInstance) (t : Task i.1) : ℕ :=
  i.2.getD t 0

/-- Well-formedness of an instance: it is a well-formed PRECEDENCE CONSTRAINED SCHEDULING
instance (unit processing times, `m > 0`, the listed pairs name jobs and form a strict partial
order, `K > 0`), there is one release date per job, and the precedence relation is an in-tree:
no job has more than one immediate successor. -/
def WellFormed (i : ParallelMachinesInTreeReleaseMakespanInstance) : Prop :=
  PrecedenceConstrainedScheduling.WellFormed i.1 ∧ i.2.length = i.1.1.length ∧
    ∀ t a b, ImmediatePredecessor i.1 t a → ImmediatePredecessor i.1 t b → a = b

/-- Some schedule of the unit-time jobs on `m` machines respects the release dates and the
precedence constraints and has makespan at most `K`. -/
def ParallelMachinesInTreeReleaseMakespanFeasible
    (i : ParallelMachinesInTreeReleaseMakespanInstance) : Prop :=
  ∃ σ : Task i.1 → ℕ, (∀ u, (running i.1 σ u).card ≤ i.1.2.1) ∧
    (∀ t, releaseDate i t ≤ σ t) ∧
    (∀ t t', Prec i.1 t t' → σ t + taskLength i.1 t ≤ σ t') ∧
    ∀ t, σ t + taskLength i.1 t ≤ i.1.2.2.2

open Classical in
/-- `P|intree; r_i; p_i = 1|C_max` as a decision problem over bitstrings. -/
noncomputable def parallelMachinesInTreeReleaseMakespanDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ParallelMachinesInTreeReleaseMakespanInstance) x with
  | some i => decide (WellFormed i ∧ ParallelMachinesInTreeReleaseMakespanFeasible i)
  | none => false

/-- **`P|intree; r_i; p_i = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted parallelMachinesInTreeReleaseMakespan_mem_NP :
    parallelMachinesInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to `P|intree; r_i; p_i = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Garey and Johnson (1977); Brucker and Knust,
*Complexity results for scheduling problems*. -/
public theorem_wanted satDec_polyManyOneRed_parallelMachinesInTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec parallelMachinesInTreeReleaseMakespanDec

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespan
