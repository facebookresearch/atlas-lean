/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition
(2000), problem MINIMUM SEQUENCING WITH RELEASE TIMES;
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (`1|rⱼ|∑ Cⱼ` is NP-hard).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

/-!
# SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

INSTANCE: a set `T` of tasks, for each task `t ∈ T` a release time `r(t)`, a length
`l(t) ∈ ℤ⁺` and a weight `w(t) ∈ ℤ⁺`, and a positive integer `K`. QUESTION: is there a
one-processor schedule `f` for `T` that obeys the release times (`f(t) ≥ r(t)` for every task)
such that the weighted sum of completion times `∑_{t ∈ T} w(t) (f(t) + l(t))` is at most `K`?

This is the decision version, with bound `K`, of Crescenzi and Kann's MINIMUM SEQUENCING
WITH RELEASE TIMES (`1|rⱼ|∑ wⱼCⱼ`). Crescenzi and Kann define the schedule as a function
`f : T → ℕ` such that at every time `u` the set `S(u)` of tasks `t` with `f(t) ≤ u < f(t) + l(t)`
has one element; read literally ("`|S(u)| = 1` for all `u ≥ 0`") no schedule would exist after
the last task finishes, so this is the usual one-task-at-a-time condition `|S(u)| ≤ 1`, which for
positive lengths is Garey and Johnson's one-processor schedule ([SS1]: `σ` one-to-one, and
`σ(t) > σ(t')` implies `σ(t) ≥ σ(t') + l(t')`), the predicate `IsOneProcessorSchedule` reused
from `SequencingToMinimizeWeightedTardinessDefs`. Crescenzi and Kann write `r(t) ∈ ℤ⁺`;
release times here are in `ℤ₀⁺`, as in Lenstra, Rinnooy Kan and Brucker and in
`TotalCompletionTimeWithReleaseTimesWanted` (adding one to every release time maps the
instances with release times `0` into those with positive release times, raising every cost by
`∑ w(t)`). The case `w(t) = 1` for all `t` is `1|rⱼ|∑ Cⱼ`
(`TotalCompletionTimeWithReleaseTimesWanted`), NP-hard by Lenstra, Rinnooy Kan and Brucker
(1977), Theorem 4(a); its instances are instances of this problem with all weights `1` and the
same answer, so this problem is NP-hard too. It is in NP: in a schedule of cost at most `K` every
start time is below `K` (weights are positive), so the start times form a certificate of
polynomial size.

The tasks are `Fin n`, one per listed triple `(l(t), r(t), w(t))`. Binary encoding of all
numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted weightedCompletionTimeWithReleaseTimes_mem_NP :
    weightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann (2000), MINIMUM SEQUENCING WITH RELEASE
TIMES; Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 4(a). -/
public theorem_wanted satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedCompletionTimeWithReleaseTimesDec

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
