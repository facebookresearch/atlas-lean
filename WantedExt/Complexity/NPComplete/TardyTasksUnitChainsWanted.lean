/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING TO MINIMIZE TARDY TASKS with unit lengths and chains is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS2] SEQUENCING TO MINIMIZE TARDY
TASKS (comment: remains NP-complete even if all task lengths are 1 and `<` consists only of
"chains", credited to Lenstra 1977);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single
machine", European Journal of Operational Research 4 (1980), 270-275,
doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, pⱼ = 1|∑ Uⱼ`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

/-!
# SEQUENCING TO MINIMIZE TARDY TASKS with unit lengths and chains is NP-complete

INSTANCE: a set `T` of tasks, a partial order `<` on `T`, for each task `t ∈ T` a length
`l(t) = 1` and a deadline `d(t) ∈ ℤ⁺`, and a positive integer `K ≤ |T|`, where `<` consists only
of "chains" (each task has at most one immediate predecessor and at most one immediate
successor). QUESTION: is there a one-processor schedule `σ` for `T` that obeys the precedence
constraints (`t < t'` implies `σ(t) + l(t) ≤ σ(t')`) and such that there are at most `K` tasks
`t ∈ T` for which `σ(t) + l(t) > d(t)`?

This is SEQUENCING TO MINIMIZE TARDY TASKS ([SS2]) restricted to unit lengths and chain-like
precedence, the case Lenstra and Rinnooy Kan prove NP-hard (`1|chains, pⱼ = 1|∑ Uⱼ`). Since
every length is `1`, the instance lists only the deadlines; the tasks are `Fin n`, one per
listed deadline. A one-processor schedule is Garey and Johnson's [SS1] notion, reused from
`SequencingToMinimizeWeightedTardinessDefs` (`IsOneProcessorSchedule`, a one-to-one
`σ : T → ℤ₀⁺` with `σ(t) > σ(t')` implying `σ(t) ≥ σ(t') + l(t')`). The partial order is
given by the list of its pairs `(t, t')` with `t < t'`, required to be a strict order
(Mathlib's `IsStrictOrder`). The chain condition is the source's parenthetical definition:
`t` is an immediate predecessor of `t'` when `t < t'` and no task `c` has `t < c < t'`.
Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP for unit lengths and chains.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted tardyTasksUnitChains_mem_NP :
    tardyTasksUnitChainsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS for unit lengths and chains.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS2], comment; Lenstra and
Rinnooy Kan (1980), Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_tardyTasksUnitChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tardyTasksUnitChainsDec

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
