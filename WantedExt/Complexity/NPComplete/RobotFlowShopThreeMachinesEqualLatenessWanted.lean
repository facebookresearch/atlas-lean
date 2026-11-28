/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max` is
# NP-complete

Source:
S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück
(1999) (not available; the result is recorded by Brucker and Knust);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `f_1ro` (flow-shop problems with
transportation times and a single robot), entry `F3;R1|p_ij=p;t_ik|L_max` (minimal NP-hard in
the strong sense, citing Knust 1999);
J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation
times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (the robot model).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness

open RobotFlowShopThreeMachinesEqualReleaseMakespan (IsEqualRobotSchedule)

/-!
# ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max`

INSTANCE: machines `M_1, M_2, M_3` in a flow shop; jobs `1, …, n`, job `i` consisting of
operations `O_i1, O_i2, O_i3` of equal length `p` (`p_ij = p`, `p ∈ ℤ⁺` part of the input),
`O_ij` processed on `M_j`; each machine processes at most one operation at a time; between `M_k`
and `M_(k+1)` (`k = 1, 2`) job `i` is carried by a single transport robot, the transport taking
`t_ik ∈ ℤ₀⁺` time units; the robot carries at most one job at a time; job `i` has a due date
`d_i ∈ ℤ₀⁺`; and an integer `y`. QUESTION: is there a feasible schedule whose maximum lateness
`L_max = max_i (C_i - d_i)` is at most `y`, where `C_i` is the completion time of `O_i3`?

This is `F3;R1|p_ij=p;t_ik|L_max` in the notation of the Brucker-Knust classification, which
records it as minimal NP-hard in the strong sense, credited to Knust's thesis (1999), which was
not available. The robot model is that of Hurink and Knust (Section 1): one robot transports
every job between consecutive machines, handles one job at a time, its empty moves take no time,
and buffers are unlimited.

Encoding. The schedules are those of `F3;R1|p_ij=p;t_ik;r_i|C_max`
(`IsEqualRobotSchedule` of `RobotFlowShopThreeMachinesEqualReleaseMakespanWanted`), without
release dates. Jobs are listed one per entry as `(t_i1, t_i2, d_i)`; jobs are `Fin n`. A
schedule gives job `i` start times `a i`, `c i`, `f i` of its operations on `M_1`, `M_2`, `M_3`
and start times `b i`, `e i` of its two transports: a job's steps follow each other
(`a i + p ≤ b i`, `b i + t_i1 ≤ c i`, `c i + p ≤ e i`, `e i + t_i2 ≤ f i`), the operations on each
machine occupy pairwise disjoint sets of time units, and so do the `2n` transports.
`C_i = f i + p`. The bound `y` is an integer, encoded as a pair `(y⁺, y⁻)` of naturals
representing `y⁺ - y⁻`, as in `RobotFlowShopUnitReleaseLatenessWanted`
(`F2;R1|p_ij=1;t_i;r_i|L_max`); `C_i - d_i ≤ y⁺ - y⁻` is stated over `ℕ` as
`C_i + y⁻ ≤ d_i + y⁺`. Well-formedness asks for `p > 0` and at least one job, so that `L_max`
is a maximum over a nonempty set. With integer data, integer start times lose no generality.
Membership in NP: some optimal schedule starts every step by `∑_i (3p + t_i1 + t_i2)`, so start
times form a certificate of polynomial size. Binary encoding of all numbers (the problem is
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

/-- An instance: the jobs `(t_i1, t_i2, d_i)` (transport times from `M_1` to `M_2` and from `M_2`
to `M_3`, due date), one per entry, the processing time `p`, and the bound `y` as a pair
`(y⁺, y⁻)` with `y = y⁺ - y⁻`. -/
abbrev RobotFlowShopThreeMachinesEqualLatenessInstance := List (ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)

/-- The jobs of the instance, `Fin n` for `n` listed jobs. -/
abbrev Job (i : RobotFlowShopThreeMachinesEqualLatenessInstance) : Type := Fin i.1.length

/-- The transport time `t_i1` of job `i` from `M_1` to `M_2`. -/
def firstTransport (i : RobotFlowShopThreeMachinesEqualLatenessInstance) (j : Job i) : ℕ :=
  (i.1.get j).1

/-- The transport time `t_i2` of job `i` from `M_2` to `M_3`. -/
def secondTransport (i : RobotFlowShopThreeMachinesEqualLatenessInstance) (j : Job i) : ℕ :=
  (i.1.get j).2.1

/-- The due date `d_i` of job `i`. -/
def dueDate (i : RobotFlowShopThreeMachinesEqualLatenessInstance) (j : Job i) : ℕ :=
  (i.1.get j).2.2

/-- Well-formedness: the processing time `p` is positive, and there is at least one job, so that
`L_max` is a maximum over a nonempty set (transport times and due dates are non-negative
integers, and the bound `y⁺ - y⁻` is an arbitrary integer). -/
def WellFormed (i : RobotFlowShopThreeMachinesEqualLatenessInstance) : Prop :=
  0 < i.2.1 ∧ i.1 ≠ []

/-- Some single-robot schedule with operations of length `p` completes every job `j` with
lateness `C_j - d_j ≤ y⁺ - y⁻`, where `C_j = f j + p`. -/
def RobotFlowShopThreeMachinesEqualLatenessFeasible
    (i : RobotFlowShopThreeMachinesEqualLatenessInstance) : Prop :=
  ∃ a b c e f, IsEqualRobotSchedule i.2.1 (firstTransport i) (secondTransport i) a b c e f ∧
    ∀ j, f j + i.2.1 + i.2.2.2 ≤ dueDate i j + i.2.2.1

open Classical in
/-- `F3;R1|p_ij=p;t_ik|L_max` as a decision problem over bitstrings. -/
noncomputable def robotFlowShopThreeMachinesEqualLatenessDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := RobotFlowShopThreeMachinesEqualLatenessInstance) x with
  | some i => decide (WellFormed i ∧ RobotFlowShopThreeMachinesEqualLatenessFeasible i)
  | none => false

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS `F3;R1|p_ij=p;t_ik|L_max` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted robotFlowShopThreeMachinesEqualLateness_mem_NP :
    robotFlowShopThreeMachinesEqualLatenessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS
`F3;R1|p_ij=p;t_ik|L_max`.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem_wanted satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesEqualLatenessDec

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness
