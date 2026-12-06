/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS15] FLOW-SHOP SCHEDULING, p. 241
(comment: with a bound `K` on the sum of the completion times in place of the deadline, the
problem is NP-complete in the strong sense even if `m = 2`);
M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling",
Mathematics of Operations Research 1 (1976), 117-129, doi:10.1287/moor.1.2.117.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

/-!
# TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME is NP-complete

INSTANCE: a set `J` of jobs, each job `j ∈ J` consisting of `m = 2` tasks `t_1[j]`, `t_2[j]`
(task `t_i[j]` runs on processor `i`), a length `l(t) ∈ ℤ₀⁺` for each such task, and a bound
`K ∈ ℤ⁺`. QUESTION: is there a flow-shop schedule for `J` such that the sum, over all `j ∈ J`,
of `σ_m(j) + l(t_m[j])` is at most `K`?

This is FLOW-SHOP SCHEDULING ([SS15], `FlowShopScheduling`) with `m = 2` and the goal
of meeting the overall deadline replaced by a bound `K` on the sum of the jobs' completion
times (Garey and Johnson's comment to [SS15]; the mean flow time is that sum divided by `|J|`).
The instance type `FlowShopScheduling.FlowShopSchedulingInstance`, the task lengths
`FlowShopScheduling.len` and `FlowShopScheduling.WellFormed` are the parent's; the last
component of the instance is the bound `K ∈ ℤ⁺` in place of the deadline `D ∈ ℤ⁺`, and
`WellFormed` adds `m = 2`. The schedule conditions are the parent's (one task at a time on each
processor, each job's tasks in processor order) with the deadline condition replaced by the
bound on the sum of the completion times `σ p j + l(t_p[j])` on the last processor `p`
(`p + 1 = m`), plus the requirement of [SS1] that each one-processor schedule `σ_i` is
one-to-one: tasks of length `0` count, so without it several zero-length jobs could share a
start time and lower the sum. Processors are `Fin m` (`i = 0, 1`), jobs `Fin |J|`. Binary
encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted twoProcessorFlowShopMeanFlowTime_mem_NP :
    twoProcessorFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS15], comment; Garey, Johnson
and Sethi (1976). -/
public theorem_wanted satDec_polyManyOneRed_twoProcessorFlowShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFlowShopMeanFlowTimeDec

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
