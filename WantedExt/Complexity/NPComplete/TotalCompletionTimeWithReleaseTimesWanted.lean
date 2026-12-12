/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE
WEIGHTED COMPLETION TIME (comment: with individual task release times instead of the partial
order, NP-complete in the strong sense even if all task weights are 1);
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (KNAPSACK reduces to `1|rⱼ|∑ Cⱼ`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

/-!
# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES is NP-complete

INSTANCE: a set `T` of tasks, for each task `t ∈ T` a length `l(t) ∈ ℤ⁺` and a release time
`r(t) ∈ ℤ₀⁺`, and a positive integer `K`. QUESTION: is there a one-processor schedule `σ` for
`T` with `σ(t) ≥ r(t)` for all `t ∈ T` such that the sum, over all `t ∈ T`, of
`σ(t) + l(t)` is `K` or less?

This is SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME ([SS4]) with individual release times
in place of the partial order and every task weight `w(t) = 1` (`1|rⱼ|∑ Cⱼ`), so the weights
are not part of the instance. A one-processor schedule (Garey and Johnson, [SS1]) is a
one-to-one function `σ : T → ℤ₀⁺` with `σ(t) > σ(t')` implying `σ(t) ≥ σ(t') + l(t')`; the
predicate `IsOneProcessorSchedule` is reused from `SequencingToMinimizeWeightedTardinessDefs`.
The tasks are `Fin n`, one per listed pair `(l(t), r(t))`. Binary encoding of all numbers (the
problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted totalCompletionTimeWithReleaseTimes_mem_NP :
    totalCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4]; Lenstra, Rinnooy Kan, and
Brucker (1977), Theorem 4(a). -/
public theorem_wanted satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalCompletionTimeWithReleaseTimesDec

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
