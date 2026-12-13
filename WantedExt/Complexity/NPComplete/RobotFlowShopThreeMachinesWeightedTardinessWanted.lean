/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i` is NP-complete

Source:
S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück
(1999) (not available; the result is recorded by Brucker and Knust);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `f_1ro` (flow-shop problems with
transportation times and a single robot), entry `F3;R1|p_ij=1;t_ik|Σw_iT_i` (minimal NP-hard in
the strong sense, citing Knust 1999);
J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation
times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (the robot model).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

/-!
# ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i` is NP-complete

INSTANCE: machines `M_1, M_2, M_3` in a flow shop; jobs `1, …, n`, job `i` consisting of
operations `O_i1, O_i2, O_i3` of unit length (`p_ij = 1`), `O_ij` processed on `M_j`; each
machine processes at most one operation at a time; between `M_k` and `M_(k+1)` (`k = 1, 2`) job
`i` is carried by a single transport robot, the transport taking `t_ik ∈ ℤ₀⁺` time units; the
robot carries at most one job at a time; job `i` has a due date `d_i` and a weight `w_i` (in
`ℤ₀⁺`); and a bound `K ∈ ℤ₀⁺`. QUESTION: is there a feasible schedule with total weighted
tardiness `∑_i w_i max(0, C_i - d_i) ≤ K`, where `C_i` is the completion time of `O_i3`?

The robot model is that of Hurink and Knust (Section 1): a single robot transports every job
between consecutive machines, handles one job at a time, its empty moves take no time ("empty
moving times of the robot are negligible"), and buffers are unlimited. Brucker and Knust record
`F3;R1|p_ij=1;t_ik|Σw_iT_i` as minimal NP-hard in the strong sense, credited to Knust's thesis
(1999), which was not available.

Encoding. Jobs are listed one per entry as `(t_i1, t_i2, d_i, w_i)`; jobs are `Fin n`. A schedule
gives job `i` start times `a i`, `c i`, `f i` of its operations on `M_1`, `M_2`, `M_3` and start
times `b i`, `e i` of its two transports. A job's steps follow each other: `a i + 1 ≤ b i`,
`b i + t_i1 ≤ c i`, `c i + 1 ≤ e i`, `e i + t_i2 ≤ f i`. With unit operations a machine processes
one operation at a time exactly when its start times are pairwise different. The `2n` transports
occupy pairwise disjoint sets of time units `[b i, b i + t_i1)` and `[e i, e i + t_i2)`
(`Finset.Ico`; a transport of length `0` occupies none). `C_i = f i + 1`. With integer data, integer
start times lose no generality. Membership in NP is the certificate argument: shifting steps earlier
while the schedule stays feasible increases no completion time, so every start time can be taken at
most `∑_i (3 + t_i1 + t_i2)`, and the start times are checked in polynomial time. Binary encoding of
all numbers (the problem is NP-hard in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted robotFlowShopThreeMachinesWeightedTardiness_mem_NP :
    robotFlowShopThreeMachinesWeightedTardinessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem_wanted satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesWeightedTardinessDec

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
