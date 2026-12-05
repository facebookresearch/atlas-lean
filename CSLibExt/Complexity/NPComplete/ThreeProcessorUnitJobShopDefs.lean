/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs

/-!
# THREE-PROCESSOR UNIT-TIME JOB-SHOP SCHEDULING (J3|p_ij=1|Cmax): definitions

INSTANCE: a set `J` of jobs, each job `j ∈ J` consisting of an ordered collection of tasks
`t_k[j]`, `1 ≤ k ≤ n_j`, each of length `l(t) = 1`, for each task `t` a processor
`p(t) ∈ {1, 2, 3}`, where `p(t_k[j]) ≠ p(t_{k+1}[j])` for all `j ∈ J` and `1 ≤ k < n_j`, and a
deadline `D ∈ ℤ⁺`. QUESTION: is there a (nonpreemptive) job-shop schedule for `J` on the
`m = 3` processors that meets the overall deadline `D`, i.e. whose makespan `max_j C_j` is at
most `D`?

This is `J3|p_ij=1|C_max` in the Brucker-Knust classification, the problem Lenstra and
Rinnooy Kan prove NP-complete: the restriction of THREE-PROCESSOR JOB-SHOP SCHEDULING with
equal task lengths (`WantedExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopWanted`),
whose common length is part of the instance, to the common length `1`. The instance type,
JOB-SHOP SCHEDULING's `JobShopSchedulingFeasible` and the equal-length restriction's
`RestrictedWellFormed` (`m = 3`, all tasks of one length) are reused unchanged; unit lengths
are added to well-formedness.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP
SCHEDULING, comment: "If in the nonpreemptive case all tasks have the same length, the problem
is NP-complete for `m = 3`";
J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization
problems", Annals of Discrete Mathematics 4 (1979), 121-140,
doi:10.1016/S0167-5060(08)70821-5 (cited by Garey and Johnson as [Lenstra and Rinnooy Kan,
1978b]);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop`, entry
`J3|p_ij=1|C_max` (minimal NP-hard in the strong sense, citing Lenstra and Rinnooy Kan 1979).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

/-- Well-formedness of an instance of the restriction: the instance is a well-formed
THREE-PROCESSOR JOB-SHOP SCHEDULING instance with equal task lengths (a well-formed JOB-SHOP
SCHEDULING instance with `m = 3` whose tasks all have one length), and every task has length
`1`. -/
def RestrictedWellFormed (i : JobShopSchedulingInstance) : Prop :=
  ThreeProcessorEqualLengthJobShop.RestrictedWellFormed i ∧ ∀ job ∈ i.2.1, ∀ t ∈ job, t.1 = 1

open Classical in
/-- THREE-PROCESSOR UNIT-TIME JOB-SHOP SCHEDULING, as a decision problem over bitstrings. -/
noncomputable def threeProcessorUnitJobShopDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := JobShopSchedulingInstance) x with
  | some i => decide (RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
