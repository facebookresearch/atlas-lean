/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPURPOSE-MACHINE OPEN SHOP OMPM2|chains|Cmax is NP-complete

Source:
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Shop problems with multipurpose machines" (`OMPM2|chains|C_max`, minimal NP-hard in the
strong sense, credited to V. S. Tanaev, Y. N. Sotskov, and V. A. Strusevich, *Scheduling Theory.
Multi-Stage Systems*, Kluwer (1994), doi:10.1007/978-94-011-1192-8, which was not available;
their two-machine open shop `O2|chains|C_max` is the case `μ_j = {M_j}`);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop
model).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

/-!
# MULTIPURPOSE-MACHINE OPEN SHOP OMPM2|chains|Cmax is NP-complete

INSTANCE: two machines `M_1, M_2`; an MPM open shop with `r ≥ 1` stages and nonempty machine sets
`μ_1, …, μ_r ⊆ {M_1, M_2}`, pairwise different; jobs `J_1, …, J_n`, each consisting of `r`
operations `O_i1, …, O_ir` with processing times `p_ij ∈ ℤ₀⁺`, where `O_ij` is processed by one
machine of `μ_j`, and the operations of a job are processed in any order but no two of them at
the same time; a precedence relation on the jobs consisting of disjoint chains (each job has at
most one immediate predecessor and at most one immediate successor), where `i → k` means that
no operation of `k` starts before `J_i` is completed; and a bound `K`. Each machine processes at
most one operation at a time. QUESTION: is there a feasible schedule with makespan
`max_i C_i ≤ K`, where `C_i` is the completion time of job `i` (that of its last operation)?

This is Brucker and Knust's `OMPM2|chains|C_max`, which they classify as NP-hard in the strong
sense, citing Tanaev, Sotskov, and Strusevich (1994) for the two-machine open shop
`O2|chains|C_max`, the case `r = 2`, `μ_1 = {M_1}`, `μ_2 = {M_2}`. It is `OMPM||C_max`
(`MultipurposeOpenShopMakespanDefs`) with `m = 2` and chain precedences: the instance pairs that
module's instance (`m`, the machine sets, one list of processing times per job, `K`) with the
chain arcs `(i, k)` (`J_i` the immediate predecessor of `J_k`), and `WellFormed` is that module's
well-formedness plus `m = 2` and `F3UnitChainsLateJobs.ChainsWellFormed` (distinct arcs naming
jobs, no job with two immediate successors or two immediate predecessors, no cycle). The schedule
is `IsMPMOpenShopSchedule` (`MultipurposeOpenShopPrecedenceMakespanDefs`) with the makespan
bound through `completionTime` (`MultipurposeFlowShopPrecedenceMakespanDefs`), plus, for every
arc `(i, k)` (`Prec` of the listed arcs), `C_i ≤ σ k s` for every operation of `k`, as in
`IsMPMOpenShopPrecedenceSchedule`; respecting every arc respects every pair of the generated
order. Binary encoding of all numbers. Membership in NP: the machines and start times (each at
most `K`) are a certificate checked in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **`OMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted multipurposeOpenShopTwoMachinesChainsMakespan_mem_NP :
    multipurposeOpenShopTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to `OMPM2|chains|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification; Tanaev, Sotskov, and
Strusevich (1994). -/
public theorem_wanted satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopTwoMachinesChainsMakespanDec

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
