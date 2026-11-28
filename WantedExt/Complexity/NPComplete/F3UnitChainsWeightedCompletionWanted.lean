/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` is NP-complete

Source:
V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*,
Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994),
doi:10.1007/978-94-011-1192-8; recorded as strongly NP-hard (a minimal NP-hard problem) in
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Flow-shop problems
without preemption" (University of Osnabrück,
http://www2.informatik.uni-osnabrueck.de/knust/class/), problem `F3|p_ij=1;chains|Σw_iC_i`,
credited to Tanaev et al. (1994).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import WantedExt.Complexity.NPComplete.F3UnitChainsLateJobsWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion

open F3UnitChainsLateJobs (ChainsWellFormed IsSchedule)

/-!
# FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` is NP-complete

There are three machines `M₁, M₂, M₃` in a flow shop and `n` jobs. Each job `i` consists of three
operations `O_i1, O_i2, O_i3` with unit processing times (`p_ij = 1`); `O_ij` is processed on
`M_j`, and `O_i,j+1` cannot start before `O_ij` is completed. Each machine processes at most one
operation at a time. The jobs are subject to precedence constraints forming chains (every job
has at most one immediate predecessor and at most one immediate successor): if `i` precedes `j`,
then `j` cannot start before `i` is completed. `C_i` is the completion time of the last operation
of job `i`. Each job has a weight `w_i`. Given an integer `K`, the question is whether some
feasible schedule has total weighted completion time `Σw_iC_i ≤ K`.

The chain conditions and the schedule predicate are those of `F3UnitChainsLateJobsWanted`
(`F3|p_ij=1;chains|ΣU_i`). Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance `(w, chains, K)`: the weights `w_i` of the jobs `0, …, n - 1` (`n` is the length of
the list), the chain arcs `(i, j)` (job `i` immediately precedes job `j`), and the bound `K`. -/
abbrev F3UnitChainsWeightedCompletionInstance := List ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness: the arcs form chains on the jobs (`F3UnitChainsLateJobs.ChainsWellFormed`). -/
def WellFormed (i : F3UnitChainsWeightedCompletionInstance) : Prop :=
  ChainsWellFormed i.1.length i.2.1

/-- Some feasible schedule (`F3UnitChainsLateJobs.IsSchedule`) has total weighted completion time
at most `K`, with `C_j = S j 2 + 1`. -/
def F3UnitChainsWeightedCompletionFeasible (i : F3UnitChainsWeightedCompletionInstance) : Prop :=
  ∃ S : Fin i.1.length → Fin 3 → ℕ, IsSchedule i.1.length i.2.1 S ∧
    ∑ j, i.1.get j * (S j 2 + 1) ≤ i.2.2

open Classical in
/-- `F3|p_ij=1;chains|Σw_iC_i` as a decision problem over bitstrings. -/
noncomputable def f3UnitChainsWeightedCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := F3UnitChainsWeightedCompletionInstance) x with
  | some i => decide (WellFormed i ∧ F3UnitChainsWeightedCompletionFeasible i)
  | none => false

/-- **FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted f3UnitChainsWeightedCompletion_mem_NP :
    f3UnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Tanaev, Sotskov and Strusevich (1994), as recorded in the
Brucker-Knust classification of scheduling problems. -/
public theorem_wanted satDec_polyManyOneRed_f3UnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec f3UnitChainsWeightedCompletionDec

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion
