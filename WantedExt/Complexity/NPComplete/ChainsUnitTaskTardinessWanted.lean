/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times is NP-complete

Source:
J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with
precedence constraints", ORSA Journal on Computing 2 (1990), 346-352,
doi:10.1287/ijoc.2.4.346 (`1|chains, pⱼ = 1|∑ Tⱼ`);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single
machine", European Journal of Operational Research 4 (1980), 270-275,
doi:10.1016/0377-2217(80)90111-3 (the scheduling model and the chain-like precedence relation);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (single machine problems:
`1|chains; pᵢ = 1|∑ Tᵢ`, minimal NP-hard in the strong sense, Leung and Young (1990)).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

/-!
# SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times is NP-complete

INSTANCE: jobs `J₁, …, Jₙ` to be processed on a single machine that executes at most one job at
a time, each requiring one unit of processing time (`pⱼ = 1`) and having a due date `dⱼ`; a
precedence relation `→` on the jobs that is chain-like (each job has at most one immediate
predecessor and at most one immediate successor); and a bound `K`. QUESTION: is there a schedule
respecting the precedence relation (`Jⱼ → Jₖ` requires `Jⱼ` to be completed before `Jₖ` can
start) whose total tardiness `∑ⱼ Tⱼ`, with `Tⱼ = max{0, Cⱼ - dⱼ}` for the completion time `Cⱼ`,
is at most `K`?

This is `1|chains, pⱼ = 1|∑ Tⱼ` (Leung and Young 1990), the restriction of
`1|prec, pⱼ = 1|∑ Tⱼ` (`CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs`) to
chain-like precedence relations. The instance type, the precedence relation `Prec` (the listed
pairs `(t, t')` with `t → t'`), that module's well-formedness condition (unit lengths and unit
weights, positive due dates and positive `K` as in Garey and Johnson's [SS5], listed pairs that
name jobs and form a strict partial order) and its question (a one-processor schedule obeying the
precedence constraints with weighted tardiness at most `K`; with unit weights this is the total
tardiness) are reused unchanged. The chain condition is added to `WellFormed`, in Lenstra and
Rinnooy Kan's words: `t` is an immediate predecessor of `t'` (and `t'` an immediate successor of
`t`) when `t → t'` and no job `c` has `t → c → t'`; each job has at most one immediate
predecessor and at most one immediate successor. Binary encoding of all numbers.

Leung and Young prove NP-hardness. Membership in NP holds because a schedule is a certificate of
polynomial size: removing idle time keeps the job order and never increases a completion time,
so a schedule with total tardiness at most `K` can be taken with all start times below `n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted chainsUnitTaskTardiness_mem_NP :
    chainsUnitTaskTardinessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Leung and Young (1990) (abstract). The scheduling model and
the chain-like precedence relation are those of Lenstra and Rinnooy Kan (1980), Section 1, who leave
the $\sum T_j$ case open. -/
public theorem_wanted satDec_polyManyOneRed_chainsUnitTaskTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitTaskTardinessDec

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
