/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES is NP-complete

Source:
W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness
problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Chapter 2, Theorem 1;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück
(online tables), class "Flow-shop problems with transportation delays" (records the problem
`F2|tⱼ ∈ {T₁, T₂}|Cmax` as minimal NP-hard, citing Yu (1996)).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

/-!
# TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES is NP-complete

INSTANCE: two machines `M₁`, `M₂`, each available at time zero and processing at most one job
at a time; `n` jobs, job `j` with processing time `p₁ⱼ ∈ ℤ₀⁺` on `M₁` and `p₂ⱼ ∈ ℤ₀⁺` on `M₂`
and a delay `lⱼ`, the minimum amount of time between the completion of job `j` on `M₁` and its
start on `M₂`, where every delay equals one of two given values `T₁, T₂ ∈ ℤ₀⁺`; and a bound
`K ∈ ℤ₀⁺`. QUESTION: is there a feasible schedule whose makespan (the completion time of the
last job on `M₂`) is at most `K`?

This is the decision version of `F2|lⱼ ∈ {T₁, T₂}|Cmax` (in the Brucker-Knust tables
`F2|tⱼ ∈ {T₁, T₂}|Cmax`, delays as transportation times). Delays occupy no machine, and any
number of jobs may be between the machines at once. Schedules need not process the jobs in the
same order on both machines. Yu proves the problem strongly NP-hard already when
`p₁ⱼ = p₂ⱼ` for every job and the delays take the two values `l` and `0`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted twoMachineFlowShopTwoDelayValues_mem_NP :
    twoMachineFlowShopTwoDelayValuesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu (1996), Chapter 2, Theorem 1; Brucker and Knust
(classification tables). -/
public theorem_wanted satDec_polyManyOneRed_twoMachineFlowShopTwoDelayValues :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineFlowShopTwoDelayValuesDec

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
