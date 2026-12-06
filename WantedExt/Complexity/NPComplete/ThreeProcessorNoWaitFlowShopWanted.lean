/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING,
p. 242 (comment: "Open for fixed `m = 3`");
H. Röck, "The three-machine no-wait flow shop is NP-complete", Journal of the ACM 31 (1984),
336-345, doi:10.1145/62.65.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

/-!
# THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING is NP-complete

INSTANCE: a set `J` of jobs, each job `j ∈ J` consisting of `m = 3` tasks `t₁[j], t₂[j], t₃[j]`
(with `tᵢ[j]` to be executed by processor `i`), a length `l(t) ∈ ℤ₀⁺` for each such task `t`,
and an overall deadline `D ∈ ℤ⁺`. QUESTION: is there a flow-shop schedule for `J` that meets
the overall deadline and has the property that, for each `j ∈ J` and `1 ≤ i < 3`,
`σᵢ₊₁(j) = σᵢ(j) + l(tᵢ[j])`?

This is the restriction of NO-WAIT FLOW-SHOP SCHEDULING ([SS16],
`NoWaitFlowShopSchedulingDefs`) to `m = 3`, which Garey and Johnson list as open and Röck
proved NP-complete in the strong sense. The instance type,
`NoWaitFlowShopScheduling.WellFormed` and
`NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingFeasible` are the parent's, unchanged;
`WellFormed` adds `m = 3`. Röck states the result for the permutation flow shop; with
one-to-one one-processor schedules a no-wait schedule processes the jobs in the same order on
every processor, so the no-wait problem is the permutation problem.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted threeProcessorNoWaitFlowShop_mem_NP :
    threeProcessorNoWaitFlowShopDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment; Röck (1984). -/
public theorem_wanted satDec_polyManyOneRed_threeProcessorNoWaitFlowShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorNoWaitFlowShopDec

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
