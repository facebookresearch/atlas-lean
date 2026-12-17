/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (1|p_i=p;r_i|Σw_iT_i) is NP-complete

Source:
Z.-L. Chen and N. G. Hall, "Strong NP-hardness and approximation algorithm for weighted tardiness
with release dates and identical processing times", arXiv:2609.28751 (2026), Section 3 and
Theorem 1 (preprint);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `ein_ma` (single
machine problems), entry `1|p_i=p;r_i|Σw_iT_i` (listed as open).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

/-!
# EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (1|p_i=p;r_i|Σw_iT_i) is NP-complete

INSTANCE: a common processing time `p ∈ ℤ⁺`; jobs `1, …, N`, each with a release date `r_j` and a
due date `d_j` (nonnegative integers) and a weight `w_j ∈ ℤ⁺`; and a nonnegative integer `K`.
QUESTION: is there a nonpreemptive schedule on one machine, job `j` processed during
`[s_j, s_j + p)` with `s_j ≥ r_j` and these intervals pairwise disjoint, whose total weighted
tardiness `∑_j w_j max{0, C_j - d_j}`, where `C_j = s_j + p`, is at most `K`?

This is the decision version of `1|r_j, p_j = p|∑ w_j T_j` as Chen and Hall (2026) state it in
their Section 3: `p` and the weights are positive integers, the release and due dates are
nonnegative integers, the common processing time is part of the instance, and the bound `K` is a
nonnegative integer. Their Theorem 1 proves it strongly NP-complete, by a reduction from MAX-CUT,
even when `d_j ≥ r_j + p` for every job. Brucker and Knust's classification (class `ein_ma`, last
updated 2006) lists the problem as open; the result is from a preprint.

Chen and Hall allow real start times and show (their left-shifting argument, equation (1)) that
every feasible schedule can be replaced by one with integral start times and no greater cost;
start times here are natural numbers. Since `p > 0`, pairwise disjoint intervals
`[s_j, s_j + p)` are Garey and Johnson's one-processor schedule ([SS1]: `σ` one-to-one, and
`σ(t) > σ(t')` implies `σ(t) ≥ σ(t') + l(t')`) with every length `l(t) = p`; the predicate
`IsOneProcessorSchedule` is reused from `SequencingToMinimizeWeightedTardinessDefs`.
Natural-number subtraction truncates at `0`, so `s_j + p - d_j` is the tardiness
`max{0, C_j - d_j}`. The jobs are `Fin N`, one per listed triple `(r_j, d_j, w_j)`. Binary
encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted equalProcessingTimeReleaseWeightedTardiness_mem_NP :
    equalProcessingTimeReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES
(`1|p_i=p;r_i|Σw_iT_i`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Chen and Hall (2026), Theorem 1 (preprint). -/
public theorem_wanted satDec_polyManyOneRed_equalProcessingTimeReleaseWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec equalProcessingTimeReleaseWeightedTardinessDec

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
