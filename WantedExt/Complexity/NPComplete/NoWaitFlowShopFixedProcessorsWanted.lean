/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NO-WAIT FLOW-SHOP SCHEDULING with a fixed number `m ≥ 4` of processors is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING,
p. 242 (comment: "NP-complete in the strong sense for any fixed `m ≥ 4`", credited to
Papadimitriou and Kanellakis);
C. H. Papadimitriou and P. C. Kanellakis, "Flowshop scheduling with limited temporary
storage", Journal of the ACM 27 (1980), 533-549, doi:10.1145/322203.322213.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

/-!
# NO-WAIT FLOW-SHOP SCHEDULING with a fixed number `m ≥ 4` of processors is NP-complete

For a fixed constant `m ≥ 4`: INSTANCE: a set `J` of jobs, each job `j ∈ J` consisting of `m`
tasks `t₁[j], …, tₘ[j]` (with `tᵢ[j]` to be executed by processor `i`), a length `l(t) ∈ ℤ₀⁺`
for each such task `t`, and an overall deadline `D ∈ ℤ⁺`. QUESTION: is there a flow-shop
schedule for `J` that meets the overall deadline and has the property that, for each `j ∈ J`
and `1 ≤ i < m`, `σᵢ₊₁(j) = σᵢ(j) + l(tᵢ[j])`?

This is the restriction of NO-WAIT FLOW-SHOP SCHEDULING ([SS16],
`NoWaitFlowShopSchedulingDefs`) to instances with exactly `m` processors, for a constant `m`
that is not part of the instance. The instance type, `NoWaitFlowShopScheduling.WellFormed` and
`NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingFeasible` are the parent's, unchanged;
`WellFormed m` adds that the instance's number of processors is `m`. Garey and Johnson state
the result for every fixed `m ≥ 4`; Papadimitriou and Kanellakis prove it for four processors.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **NO-WAIT FLOW-SHOP SCHEDULING belongs to NP for every fixed number `m ≥ 4` of processors.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted noWaitFlowShopFixedProcessors_mem_NP (m : ℕ) (hm : 4 ≤ m) :
    noWaitFlowShopFixedProcessorsDec m ∈ Cslib.Complexity.NP

/-- **SAT reduces to NO-WAIT FLOW-SHOP SCHEDULING for every fixed number `m ≥ 4` of processors.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment; Papadimitriou
and Kanellakis (1980). -/
public theorem_wanted satDec_polyManyOneRed_noWaitFlowShopFixedProcessors (m : ℕ) (hm : 4 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (noWaitFlowShopFixedProcessorsDec m)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
