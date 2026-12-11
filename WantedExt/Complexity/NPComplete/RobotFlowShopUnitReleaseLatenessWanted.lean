/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# F2;R1|p_ij=1;t_i;r_i|L_max (two-machine unit flow shop, single transport robot, release dates,
maximum lateness) is NP-complete

Source:
P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification,
class `f_1ro` (flow-shop problems with transportation times and a single robot), Universität
Osnabrück (last update 2004), entry `F2;R1|p_ij=1;t_i;r_i|L_max` (minimal NP-hard,
strongly), citing S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität
Osnabrück, Fachbereich Mathematik/Informatik (1999) (the thesis text was not available);
robot model: J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with
transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)

/-!
# F2;R1|p_ij=1;t_i;r_i|L_max is NP-complete

INSTANCE: two machines `M₁, M₂` in a flow shop and `n` jobs, each job `j` consisting of an
operation of unit length on `M₁` (`p₁ⱼ = 1`) followed by an operation of unit length on `M₂`
(`p₂ⱼ = 1`), each machine processing at most one operation at a time; between its two
operations job `j` is transported from `M₁` to `M₂` by a single robot, the transport taking
`tⱼ ∈ ℤ₀⁺`; each job `j` has a release date `rⱼ ∈ ℤ₀⁺`, before which it cannot start, and a due date
`dⱼ ∈ ℤ₀⁺`; and an integer `y`. QUESTION: is there a feasible schedule whose maximum lateness
`L_max = maxⱼ (Cⱼ - dⱼ)` is at most `y`, where `Cⱼ` is the completion time of job `j` on `M₂`?

The schedules are those of F2;R1|p_ij=1;t_i|Σw_iT_i (`IsUnitRobotFlowShopSchedule` of
`RobotFlowShopUnitWeightedTardiness`), with release dates added. The robot model is that of Hurink
and Knust (2001), Section 1: one robot carries every job from `M₁` to `M₂`, at most one job at a
time, the transport of job `j` taking `tⱼ` time units; empty moves of the robot take no time;
buffers before and after the machines are unlimited. A schedule gives the start times `σ 0 j`,
`σ 1 j` of job `j`'s operations on `M₁`, `M₂` and the start time `ρ j` of its transport: the
machines run a schedule of the unit-time flow shop with transportation delays `t`, each transport
starts after the job's operation on `M₁` and ends by the start of its operation on `M₂`, and the
transports of distinct jobs do not overlap. Job `j` starts on `M₁` no earlier than `rⱼ`.
`Cⱼ = σ 1 j + 1`. The bound `y` is an integer, encoded as a pair `(y⁺, y⁻)` of naturals representing
`y⁺ - y⁻`, as in `TwoProcessorFlowShopMaximumLatenessWanted`; `Cⱼ - dⱼ ≤ y⁺ - y⁻` is stated over `ℕ`
as `Cⱼ + y⁻ ≤ dⱼ + y⁺`. Start times are natural numbers: with integer data, starting every operation
as early as the release dates and the order of the operations on `M₁`, on the robot and on `M₂`
allow gives an integral schedule whose completion times are no later, so this does not change the
answer. An instance is well formed when it has at least one job, so that `L_max` is a maximum over a
nonempty set (release dates, transport times and due dates are non-negative integers, and `y` is any
integer). The jobs are `Fin n`, one per listed triple. Binary encoding of all numbers.

Membership in NP: some optimal schedule starts every operation by `maxⱼ rⱼ + Σⱼ (tⱼ + 2)`, so
start times form a certificate of polynomial size.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **F2;R1|p_ij=1;t_i;r_i|L_max belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted robotFlowShopUnitReleaseLateness_mem_NP :
    robotFlowShopUnitReleaseLatenessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to F2;R1|p_ij=1;t_i;r_i|L_max.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem_wanted satDec_polyManyOneRed_robotFlowShopUnitReleaseLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitReleaseLatenessDec

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
